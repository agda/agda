{-# LANGUAGE CPP #-}
-- Turning off DeepSubsumption for
-- SPECIALIZE mapTCMT :: (forall a. IO a -> IO a) -> TCM a -> TCM a
-- with GHC 9.14
{-# LANGUAGE NoDeepSubsumption #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE UnboxedTuples #-}

module Agda.TypeChecking.Monad.Base
  ( module Agda.TypeChecking.Monad.Base
  , module Agda.TypeChecking.Monad.Base.Types
  , module X
  , module Agda.Utils.Lens
  , HasOptions (..)
  , RecordFieldWarning
  , UselessPublicReason(..)
  ) where

import Prelude hiding (null)

import Control.Applicative hiding (empty)
import Control.Concurrent (forkIO)
import Control.DeepSeq
import qualified Control.Exception as E

import qualified Control.Monad.Catch as Catch
import Control.Monad.Except         ( MonadError(..), ExceptT(..), runExceptT )
import Control.Monad.IO.Class       ( MonadIO(..) )
import Control.Monad.State          ( MonadState(..), modify, StateT(..), runStateT, evalStateT )
import Control.Monad.Reader         ( MonadReader(..), ReaderT(..), runReaderT )
import Control.Monad.Trans          ( MonadTrans(..), lift )
import Control.Monad.Trans.Control  ( MonadTransControl(..), liftThrough, MonadBaseControl )
import Control.Monad.Trans.Identity ( IdentityT(..), runIdentityT )
import Control.Monad.Trans.Maybe    ( MaybeT(..) )

import Control.Parallel             ( pseq )

import Data.Array (Ix)
import Data.Function (on)
import Data.Bits
import Data.Word
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap
import qualified Data.List as List
import Data.Maybe
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map -- hiding (singleton, null, empty)
import Data.Sequence (Seq)
import Data.Set (Set, toList, fromList)
import qualified Data.Set as Set -- hiding (singleton, null, empty)
import Data.HashMap.Strict (HashMap)
import qualified Data.HashMap.Strict as HMap
import qualified Data.HashSet as HashSet
import Data.Hashable
import Data.HashSet (HashSet)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.String
import Data.Text (Text)
import qualified Data.Text.Lazy as TL
import Data.Semigroup (Sum, Max)
import Data.Time.Clock (UTCTime)

import GHC.Generics (Generic)
import GHC.Exts (oneShot, MutVar#, RealWorld)
import GHC.IORef (IORef(..))
import GHC.STRef (STRef(..))

import System.IO (hFlush, stdout)
import System.Directory

import Agda.Benchmarking (Benchmark, Phase)

import Agda.Compiler.Backend.Base (Backend_boot, Backend'_boot)
import {-# SOURCE #-} Agda.Compiler.Treeless.Pretty () -- Instances only

import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty
import Agda.Syntax.Common.Pretty.ANSI (putDocTreeLn)
import Agda.Syntax.Builtin (SomeBuiltin, BuiltinId, PrimitiveId)
import qualified Agda.Syntax.Concrete as C
import Agda.Syntax.Concrete.Definitions
  (NiceDeclaration, DeclarationWarning, declarationWarningName)
import Agda.Syntax.Concrete.Definitions.Errors
  (DeclarationException')
import qualified Agda.Syntax.Abstract as A
import Agda.Syntax.Internal as I
import Agda.Syntax.Internal.MetaVars
import Agda.Syntax.Internal.Generic (TermLike(..))
import Agda.Syntax.Parser.Monad (ParseError, ParseWarning, parseWarningName)
import Agda.Syntax.TopLevelModuleName
  (RawTopLevelModuleName, TopLevelModuleName)
import Agda.Syntax.Treeless (Compiled)
import Agda.Syntax.Notation
import Agda.Syntax.Position
import Agda.Syntax.Scope.Base
import Agda.Syntax.Info ( MetaKind(InstanceMeta, UnificationMeta), MetaNameSuggestion, MutualInfo )

import Agda.TypeChecking.Monad.Base.Types
import Agda.TypeChecking.Monad.Base.Warning qualified as W
import Agda.TypeChecking.Monad.Base.Warning (RecordFieldWarning, UselessPublicReason(..))
import Agda.TypeChecking.SizedTypes.Syntax  (HypSizeConstraint)

import Agda.TypeChecking.CompiledClause
import {-# SOURCE #-} Agda.TypeChecking.Conversion.Errors
import Agda.TypeChecking.Coverage.SplitTree
import Agda.TypeChecking.Positivity.Occurrence
import Agda.TypeChecking.Positivity.Warnings qualified as W
import Agda.TypeChecking.Free

import Agda.TypeChecking.DiscrimTree.Types

import Agda.Termination.Termination (GuardednessHelps(..))

import Agda.Interaction.Options
import Agda.Interaction.Options.Errors qualified as ErrorName
import Agda.Interaction.Options.Errors as X
  ( CannotQuoteTerm(..)
  , ErasedDatatypeReason(..)
  , NotAValidLetBinding(..)
  , NotAValidLetExpression(..)
  , NotAllowedInDotPatterns(..)
  )
import Agda.Interaction.Options.Warnings
import Agda.Interaction.Response.Base (Response_boot(..))
import Agda.Interaction.Highlighting.Precise
  (HighlightingInfo, NameKind)
import Agda.Interaction.Library
import Agda.Interaction.Library.Base ( ExeName, ExeMap, LibCache, LibErrors )

import Agda.Utils.Benchmark (MonadBench(..))
import Agda.Utils.BiMap (BiMap, HasTag(..))
import Agda.Utils.BiMap qualified as BiMap
import Agda.Utils.Boolean   ( Boolean, IsBool, fromBool, toBool )
import Agda.Utils.CallStack ( CallStack, HasCallStack, withCallerCallStack )
import Agda.Utils.ExpandCase
import Agda.Utils.FileId    ( FileDictBuilder, GetFileId(getFileId), GetIdFile(getIdFile) )
import Agda.Utils.FileId    as X ( FileId, MonadFileId( idFromFile, fileFromId ) )
import Agda.Utils.FileName
import Agda.Utils.Functor
import Agda.Utils.Hash
import Agda.Utils.IO        ( CatchIO, catchIO, showIOException )
import Agda.Utils.IORef.Strict qualified as Strict
import Agda.Utils.Lens
import Agda.Utils.List
import Agda.Utils.List1 (List1, pattern (:|))
import Agda.Utils.List1 qualified as List1
import Agda.Utils.List2 (List2, pattern List2)
import Agda.Utils.ListT
import Agda.Utils.Maybe.Strict qualified as Strict
import Agda.Utils.Monad
import Agda.Utils.Null
import Agda.Utils.Permutation
import Agda.Utils.Set1 (Set1)
import Agda.Utils.Singleton
import Agda.Utils.SmallSet (SmallSet, SmallSetElement)
import Agda.Utils.SmallSet qualified as SmallSet
import Agda.Utils.Tuple (Pair, (&&&) )
import Agda.Utils.Update
import Agda.Utils.VarSet (VarSet)
import Agda.Utils.VarSet qualified as VarSet
import Agda.Utils.Writer    ( WriterT, writerT, runWriterT )
import Agda.Utils.Atomic
import Agda.Utils.StrictReader qualified as Strict
import Agda.Utils.StrictWriter qualified as Strict
import Agda.Utils.StrictState  qualified as Strict
import Agda.Utils.Tuple.Strict qualified as Strict

import Agda.Utils.Impossible

----------------------------------------------------------------------------------------------------
-- * Type checking state
----------------------------------------------------------------------------------------------------

data TCState = TCSt
  { stPersistentState :: !PersistentTCState
    -- ^ State which persists while we build an Agda project (same main file).
  , stPreScopeState   :: !PreScopeState
    -- ^ The state which is frozen after scope checking.
  , stPostScopeState  :: !PostScopeState
    -- ^ The state which is modified after scope checking.
  }
  deriving Generic

-- | Class for monads which offer scoped access to the 'TCState', as
-- well as read-only access to the 'SessionState'.
class Monad m => ReadTCState m where
  -- | Read the current 'TCState'.
  getTCState :: m TCState

  -- | Scoped modification of the 'TCState': run the continuation where
  -- the part of the state targeted by the lens has its value altered by
  -- the given function, without modifying the state in the "enclosing"
  -- thread.
  locallyTCState :: Lens' TCState a -> (a -> a) -> m b -> m b

  -- | Read the current 'SessionState'.
  --
  -- Since the 'SessionState' is shared between threads, it is unwise to
  -- hold onto the result of this function for very long.
  getSessionState :: m SessionState

  withTCState :: (TCState -> TCState) -> m a -> m a
  withTCState = locallyTCState id

  {-# INLINE getTCState #-}
  default getTCState :: (MonadTrans t, ReadTCState n, t n ~ m) => m TCState
  getTCState = lift getTCState

  {-# INLINE locallyTCState #-}
  default locallyTCState
    :: (MonadTransControl t, ReadTCState n, t n ~ m)
    => Lens' TCState a -> (a -> a) -> m b -> m b
  locallyTCState l = liftThrough . locallyTCState l

  {-# INLINE getSessionState #-}
  default getSessionState :: (MonadTrans t, ReadTCState n, t n ~ m) => m SessionState
  getSessionState = lift getSessionState

instance ReadTCState m => ReadTCState (ListT m) where
  locallyTCState l = mapListT . locallyTCState l

instance ReadTCState m => ReadTCState (ChangeT m)
instance ReadTCState m => ReadTCState (ExceptT err m)
instance ReadTCState m => ReadTCState (IdentityT m)
instance ReadTCState m => ReadTCState (MaybeT m)
instance ReadTCState m => ReadTCState (ReaderT r m)
instance ReadTCState m => ReadTCState (StateT s m)
instance (Monoid w, ReadTCState m) => ReadTCState (WriterT w m)
instance ReadTCState m => ReadTCState (Strict.ReaderT r m)
instance ReadTCState m => ReadTCState (Strict.StateT s m)
instance (Monoid w, ReadTCState m) => ReadTCState (Strict.WriterT w m)

instance Show TCState where
  show _ = "TCSt{}"

type Backend = Backend_boot Definition TCM
type Backend' opts env menv mod def = Backend'_boot Definition TCM opts env menv mod def

type BackendForeignCode = Map BackendName ForeignCodeStack
type ImportedModules    = Set TopLevelModuleName
type UserWarnings       = Map QName Text

data PreScopeState = PreScopeState
  { stPreFileId :: !(Strict.Maybe FileId)
    -- ^ The file being type-checked, if any.
  , stPreTokens             :: !HighlightingInfo
    -- ^ Highlighting info for tokens and Happy parser warnings (but
    -- not for those tokens/warnings for which highlighting exists in
    -- 'stPostSyntaxInfo').
  , stPreNonCachedWarningInfo :: !HighlightingInfo
    -- ^ Highlighting for warnings with 'tcWarningCached' set to 'False'.
    -- Like those warnings, this must not be restored from the declaration cache.
  , stPreImports            :: !Signature  -- XX populated by scope checker
    -- ^ Imported declared identifiers.
    --   Those must not be serialized!
  , stPreImportedModules    :: !ImportedModules
      -- Andreas, 2023-08-05, issue #6750, don't make this a 'HashSet'
      -- because then the order of its @toList@ is undefined,
      -- leading to undefined deserialization order.
    -- ^ The top-level modules imported by the current module.
  , stPreImportedModulesTransitive :: !ImportedModules
      -- ^ The top-level modules transitively imported by the current module.
  , stPreVisitedModules     :: !VisitedModules   -- imports
      -- ^ Modules loaded so far.
      --   In contrast 'stDecodedModules', contains also modules that are only scope-checked.
  , stPreScope              :: !ScopeInfo
    -- generated by scope checker, current file:
    -- which modules you have, public definitions, current file, maps concrete names to abstract names.
  , stPrePatternSyns        :: !A.PatternSynDefns
    -- ^ Pattern synonyms of the current file.  Serialized.
  , stPrePatternSynImports  :: !A.PatternSynDefns
    -- ^ Imported pattern synonyms.  Must not be serialized!
  , stPreGeneralizedVars    :: !(Strict.Maybe (Set QName))
    -- ^ Collected variables we wish to generalize over; used during scope checking of terms.
    --   If 'Nothing', we are in a position where we do not support generalization,
    --   and do not accept additions to this collection.
  , stPrePragmaOptions      :: !PragmaOptions
    -- ^ Options applying to the current file. @OPTIONS@
    -- pragmas only affect this field.
  , stPreImportedBuiltins   :: !BuiltinThings
  , stPreImportedDisplayForms :: !DisplayForms
    -- ^ Display forms added by someone else to imported identifiers
  , stPreFreshInteractionId :: !InteractionId
  , stPreImportedUserWarnings :: !UserWarnings
    -- ^ Imported @UserWarning@s, not to be stored in the @Interface@
  , stPreLocalUserWarnings    :: !UserWarnings
    -- ^ Locally defined @UserWarning@s, to be stored in the @Interface@
  , stPreWarningOnImport      :: !(Strict.Maybe Text)
    -- ^ Whether the current module should raise a warning when opened
  , stPreImportedPartialDefs :: !(Set QName)
    -- ^ Imported partial definitions, not to be stored in the @Interface@
  , stPreLibCache            :: !LibCache
    -- ^ Cached @.agda-lib@ files.
  , stPreImportedMetaStore :: !RemoteMetaStore
    -- ^ Used for meta-variables from other modules.
  , stPreCopiedNames       :: !(HashMap A.QName A.QName)
    -- ^ Associates a copied name (the key) to its original name (the
    -- value). Computed by the scope checker, used to compute opaque
    -- blocks.
  , stPreNameCopies        :: !(HashMap A.QName (HashSet A.QName))
    -- ^ Associates an original name (the key) to all its copies (the
    -- value). Computed by the scope checker, used to compute opaque
    -- blocks.
  , stPreUnusedImportsState :: !UnusedImportsState
    -- ^ Information collected by the scope checker to generate warnings about unused imports.
  }
  deriving Generic

-- | Name disambiguation for the sake of highlighting.
data DisambiguatedName = DisambiguatedName NameKind A.QName
  deriving Generic

-- | Name from file position of occurrence to disambiguation.
type DisambiguatedNames = IntMap DisambiguatedName
type ConcreteNames = Map Name (List1 C.Name)

data PostNamesCheckpoints = PostNamesCheckpoints {
    stPostModuleCheckpoints   :: !ModuleCheckpoints
    -- ^ For each module remember the checkpoint corresponding to the orignal
    --   context of the module parameters.
  , stPostFreshCheckpointId   :: !CheckpointId
  } deriving (Generic)

data PostMetaState = PostMetaState {
    stPostFreshMetaId         :: !MetaId
  , stPostFreshProblemId      :: !ProblemId
  , stPostOpenMetaStore       :: !LocalMetaStore
    -- ^ Used for open meta-variables.
  , stPostSolvedMetaStore     :: !LocalMetaStore
    -- ^ Used for local, instantiated meta-variables.
  , stPostAwakeConstraints    :: !Constraints
  , stPostSleepingConstraints :: !Constraints
  , stPostOccursCheckDefs     :: !(Set QName) -- local
    -- ^ Definitions to be considered during occurs check.
    --   Initialized to the current mutual block before the check.
    --   During occurs check, we remove definitions from this set
    --   as soon we have checked them.
  } deriving (Generic)

data PostColdState = PostColdState
  { stPostFlags               :: !Flags64
  , stPostSyntaxInfo          :: !HighlightingInfo
    -- ^ Highlighting info.
  , stPostDisambiguatedNames  :: !DisambiguatedNames
    -- ^ Disambiguation carried out by the type checker.
    --   Maps position of first name character to disambiguated @'A.QName'@
    --   for each @'A.AmbiguousQName'@ already passed by the type checker.
  , stPostInteractionPoints   :: !InteractionPoints -- scope checker first
  , stPostSignature           :: !Signature
    -- ^ Declared identifiers of the current file.
    --   These will be serialized after successful type checking.
  , stPostImportsDisplayForms :: !DisplayForms
    -- ^ Display forms we add for imported identifiers
  , stPostForeignCode         :: !BackendForeignCode
    -- ^ @{-\# FOREIGN \#-}@ code that should be included in the compiled output.
    -- Does not include code for imported modules.
  , stPostCurrentModule       :: !(Strict.Maybe (Strict.Pair ModuleName TopLevelModuleName))
    -- ^ The current module is available after it has been type
    -- checked.
  , stPostPendingInstances    :: !(Set QName)
  , stPostTemporaryInstances  :: !(Set QName)
  , stPostConcreteNames       :: !ConcreteNames
    -- ^ Map keeping track of concrete names assigned to each abstract name
    --   (can be more than one name in case the first one is shadowed)
  , stPostStatistics          :: !Statistics
    -- ^ Counters to collect various statistics about meta variables etc.
    --   Only for current file.
  , stPostTCWarnings          :: !(Set TCWarning)
  , stPostMutualBlocks        :: !MutualBlocks
  , stPostLocalBuiltins       :: !BuiltinThings
  , stPostFreshMutualId       :: !MutualId
  , stPostFreshInt            :: !Int
  , stPostFreshNameId         :: !NameId
  , stPostFreshOpaqueId       :: !OpaqueId
  , stPostLocalPartialDefs    :: !(Set QName)
    -- ^ Local partial definitions, to be stored in the @Interface@
  , stPostOpaqueBlocks        :: !(Map OpaqueId OpaqueBlock)
    -- ^ Associates opaque identifiers to their actual blocks.
  , stPostOpaqueIds           :: !(Map QName OpaqueId)
    -- ^ Associates each opaque QName to the block it was defined in.
  } deriving (Generic)

-- Flags
----------------------------------------------------------------------------------------------------

-- ^ Dirty when a constraint is added, used to prevent pointer update.
-- Currently unused.
{-# INLINE stPostDirty #-}
stPostDirty :: Lens' Flags64 Bool
stPostDirty = mkFlag 0

{-# INLINE stPostAreWeCaching #-}
stPostAreWeCaching :: Lens' Flags64 Bool
stPostAreWeCaching = mkFlag 1

{-# INLINE stPostPostponeInstanceSearch #-}
stPostPostponeInstanceSearch :: Lens' Flags64 Bool
stPostPostponeInstanceSearch = mkFlag 2

{-# INLINE stPostConsideringInstance #-}
stPostConsideringInstance :: Lens' Flags64 Bool
stPostConsideringInstance = mkFlag 3

-- | Should we instantiate away blocking metas?
--   This can produce ill-typed terms but they are often more readable. See issue #3606.
--   Best set to True only for calls to pretty*/reify to limit unwanted reductions.
{-# INLINE stPostInstantiateBlocking #-}
stPostInstantiateBlocking :: Lens' Flags64 Bool
stPostInstantiateBlocking = mkFlag 4

{-# INLINE stPostInstanceHack #-}
-- ^ Is this a context where we should always try every possible
-- instance candidate? Used to support "inert improvement", see
-- @shouldBlockOverlap@ in InstanceArguments.
stPostInstanceHack :: Lens' Flags64 Bool
stPostInstanceHack = mkFlag 5

----------------------------------------------------------------------------------------------------

data PostScopeState = PostScopeState {
    stPostNamesCheckpoints :: !PostNamesCheckpoints
  , stPostMetaState        :: !PostMetaState
  , stPostColdState        :: !PostColdState
  } deriving (Generic)

-- | A part of the state that grows monotonically over the whole Agda session.
-- Shared between all threads, and never reset.
data SessionState = SessionState
  { stSessionBackends  :: [Backend]
    -- ^ Backends with their options.
  , stSessionFileDict  :: !FileDictWithBuiltins
    -- ^ Map file names to unique 'FileId' and back.
    --   Assuming we do not see terribly many different files during one Agda session,
    --   this map needs not be garbage-collected.
    --
    --   Also informs about whether a 'FileId' belongs to one of
    --   Agda's primitive and builtin modules.

  , stSessionModuleToSourceId :: !ModuleToSourceId
    -- ^ Maps 'TopLevelModuleNames' to the 'FileId's from which they
    -- were loaded.
  , stSessionInteractionOutputCallback :: InteractionOutputCallback
    -- ^ Callback function to call when there is a response
    --   to give to the interactive frontend.
    --   See the documentation of 'InteractionOutputCallback'.
    --   Set by the interactor (Terminal (default), Emacs, JSON),
    --   remaining fixed throughout the session.
  }
  deriving (Generic)

-- | A part of the state which is not reverted when an error is thrown
-- or the state is reset.
data PersistentTCState = PersistentTCSt
  { stPersistentSession :: !(Atomic SessionState)
    -- ^ State that persists for the whole Agda session.
    --   Grows monotonically, never sees any deletion.
  , stDecodedModules    :: !DecodedModules
      -- ^ Type-checked modules we visited during our Agda session.
      --   A module gets dropped from this list if its source
      --   or the source of any of its dependencies changed,
      --   or when its identity or the identity of one of its dependencies changed
      --   due to a change of the include paths.
  , stPersistentTopLevelModuleNames ::
      !(BiMap RawTopLevelModuleName ModuleNameHash)
    -- ^ Module name hashes for top-level module names (and vice
    -- versa).
  , stPersistentOptions :: CommandLineOptions
  , stAccumStatistics   :: !Statistics
    -- ^ Should be strict field.
  , stPersistLoadedFileCache :: !(Strict.Maybe LoadedFileCache)
    -- ^ Cached typechecking state from the last loaded file.
    --   Should be @Nothing@ when checking imports.
  }
  deriving Generic

data LoadedFileCache = LoadedFileCache
  { lfcCached  :: !CachedTypeCheckLog
  , lfcCurrent :: !CurrentTypeCheckLog
  }
  deriving Generic

-- | A log of what the type checker does and states after the action is
-- completed.  The cached version is stored first executed action first.
type CachedTypeCheckLog = [(TypeCheckAction, PostScopeState)]

-- | Like 'CachedTypeCheckLog', but storing the log for an ongoing type
-- checking of a module.  Stored in reverse order (last performed action
-- first).
type CurrentTypeCheckLog = [(TypeCheckAction, PostScopeState)]

-- | A complete log for a module will look like this:
--
--   * 'Pragmas'
--
--   * 'EnterSection', entering the main module.
--
--   * 'Decl'\/'EnterSection'\/'LeaveSection', for declarations and nested
--     modules
--
--   * 'LeaveSection', leaving the main module.
--
data TypeCheckAction
  = EnterSection !Erased !ModuleName !A.Telescope
  | LeaveSection !ModuleName
  | Decl !A.Declaration
    -- ^ Never a Section or ScopeDecl
  | Pragmas !PragmaOptions
  deriving (Generic)


-- | Empty session state.

initFileDict :: AbsolutePath -> FileDictWithBuiltins
initFileDict primLibDir = FileDictWithBuiltins empty empty primLibDir

initSessionState :: AbsolutePath -> SessionState
initSessionState primLibDir = SessionState
  { stSessionFileDict                  = initFileDict primLibDir
  , stSessionBackends                  = empty
  , stSessionModuleToSourceId          = empty
  , stSessionInteractionOutputCallback = defaultInteractionOutputCallback
  }

-- | Empty persistent state.

initPersistentStateFromSessionState :: Atomic SessionState -> PersistentTCState
initPersistentStateFromSessionState s = PersistentTCSt
  { stPersistentSession             = s
  , stPersistentOptions             = defaultOptions
  , stPersistentTopLevelModuleNames = empty
  , stDecodedModules                = Map.empty
  , stAccumStatistics               = empty
  , stPersistLoadedFileCache        = empty
  }

-- | An initial 'MetaId'.

initialMetaId :: MetaId
initialMetaId = MetaId
  { metaId     = 0
  , metaModule = noModuleNameHash
  }

-- | Empty state of type checker.

initPreScopeState :: PreScopeState
initPreScopeState = PreScopeState
  { stPreFileId               = empty
  , stPreTokens               = mempty
  , stPreNonCachedWarningInfo  = mempty
  , stPreImports              = emptySignature
  , stPreImportedModules      = empty
  , stPreImportedModulesTransitive = empty
  , stPreVisitedModules       = Map.empty
  , stPreScope                = emptyScopeInfo
  , stPrePatternSyns          = Map.empty
  , stPrePatternSynImports    = Map.empty
  , stPreGeneralizedVars      = mempty
  , stPrePragmaOptions        = defaultInteractionOptions
  , stPreImportedBuiltins     = Map.empty
  , stPreImportedDisplayForms = HMap.empty
  , stPreFreshInteractionId   = 0
  , stPreImportedUserWarnings = Map.empty
  , stPreLocalUserWarnings    = Map.empty
  , stPreWarningOnImport      = empty
  , stPreImportedPartialDefs  = Set.empty
  , stPreLibCache             = empty
  , stPreImportedMetaStore    = HMap.empty
  , stPreCopiedNames          = HMap.empty
  , stPreNameCopies           = HMap.empty
  , stPreUnusedImportsState   = empty
  }


initPostNamesCheckpoints :: PostNamesCheckpoints
initPostNamesCheckpoints = PostNamesCheckpoints
  { stPostModuleCheckpoints      = ModuleCheckpointsTop
  , stPostFreshCheckpointId      = 1
  }

initPostMetaState :: PostMetaState
initPostMetaState = PostMetaState
  { stPostFreshMetaId            = initialMetaId
  , stPostFreshProblemId         = 1
  , stPostOpenMetaStore          = Map.empty
  , stPostSolvedMetaStore        = Map.empty
  , stPostAwakeConstraints       = []
  , stPostSleepingConstraints    = []
  , stPostOccursCheckDefs        = Set.empty
  }

initPostFlags :: Flags64
initPostFlags = Flags64 0
  & stPostDirty                  .~ False
  & stPostAreWeCaching           .~ False
  & stPostPostponeInstanceSearch .~ False
  & stPostConsideringInstance    .~ False
  & stPostInstantiateBlocking    .~ False
  & stPostInstanceHack           .~ False

initPostColdState :: PostColdState
initPostColdState = PostColdState
  { stPostFlags                  = initPostFlags
  , stPostSyntaxInfo             = mempty
  , stPostDisambiguatedNames     = IntMap.empty
  , stPostInteractionPoints      = empty
  , stPostSignature              = emptySignature
  , stPostImportsDisplayForms    = HMap.empty
  , stPostCurrentModule          = empty
  , stPostPendingInstances       = Set.empty
  , stPostTemporaryInstances     = Set.empty
  , stPostConcreteNames          = Map.empty
  , stPostStatistics             = empty
  , stPostTCWarnings             = empty
  , stPostMutualBlocks           = empty
  , stPostLocalBuiltins          = Map.empty
  , stPostFreshMutualId          = 0
  , stPostFreshInt               = 0
  , stPostFreshNameId            = NameId 0 noModuleNameHash
  , stPostFreshOpaqueId          = OpaqueId 0 noModuleNameHash
  , stPostLocalPartialDefs       = Set.empty
  , stPostOpaqueBlocks           = Map.empty
  , stPostOpaqueIds              = Map.empty
  , stPostForeignCode            = Map.empty
  }

initPostScopeState :: PostScopeState
initPostScopeState = PostScopeState
  { stPostNamesCheckpoints = initPostNamesCheckpoints
  , stPostMetaState        = initPostMetaState
  , stPostColdState        = initPostColdState
  }

initStateIO :: IO TCState
initStateIO = initState =<< getPrimitiveLibDir

initState :: AbsolutePath -> IO TCState
initState fp = initStateFromSessionState <$> newAtomic (initSessionState fp)

initStateFromSessionState :: Atomic SessionState -> TCState
initStateFromSessionState = initStateFromPersistentState . initPersistentStateFromSessionState

initStateFromPersistentState :: PersistentTCState -> TCState
initStateFromPersistentState s = TCSt
  { stPersistentState = s
  , stPreScopeState   = initPreScopeState
  , stPostScopeState  = initPostScopeState
  }

-- * Lenses for 'TCState'

-- ** Components of 'TCState'

{-# INLINE lensPersistentState #-}
lensPersistentState :: Lens' TCState PersistentTCState
lensPersistentState = \f s -> f (stPersistentState s) <&> \ x -> s { stPersistentState = x }

{-# INLINE lensPreScopeState #-}
lensPreScopeState :: Lens' TCState PreScopeState
lensPreScopeState = \f s -> f (stPreScopeState s) <&> \ x -> s { stPreScopeState = x }

{-# INLINE lensPostScopeState #-}
lensPostScopeState :: Lens' TCState PostScopeState
lensPostScopeState = \f s -> f (stPostScopeState s) <&> \ x -> s { stPostScopeState = x }

-- ** Components of 'SessionState'

lensBackends :: Lens' SessionState [Backend]
lensBackends f s = f (stSessionBackends s) <&> \ x -> s { stSessionBackends = x }

lensFileDict :: Lens' SessionState FileDictWithBuiltins
lensFileDict f s = f (stSessionFileDict s) <&> \ x -> s { stSessionFileDict = x }

lensModuleToSourceId :: Lens' SessionState ModuleToSourceId
lensModuleToSourceId f s = f (stSessionModuleToSourceId s) <&> \ x -> s { stSessionModuleToSourceId = x }

lensFileDictBuilder :: Lens' SessionState FileDictBuilder
lensFileDictBuilder = lensFileDict . lensFileDictFileDictBuilder

lensBuiltinModuleIds :: Lens' SessionState BuiltinModuleIds
lensBuiltinModuleIds = lensFileDict . lensFileDictBuiltinModuleIds

lensPrimitiveLibDir :: Lens' SessionState PrimitiveLibDir
lensPrimitiveLibDir = lensFileDict . lensFileDictPrimitiveLibDir

lensInteractionOutputCallback :: Lens' SessionState InteractionOutputCallback
lensInteractionOutputCallback f s = f (stSessionInteractionOutputCallback s) <&> \ x -> s { stSessionInteractionOutputCallback = x }

-- ** Components of 'PersistentTCState'

lensPersistentSession :: Lens' PersistentTCState (Atomic SessionState)
lensPersistentSession f s = f (stPersistentSession s) <&> \ x -> s { stPersistentSession = x }

lensLoadedFileCache :: Lens' PersistentTCState (Strict.Maybe LoadedFileCache)
lensLoadedFileCache f s = f (stPersistLoadedFileCache s) <&> \ x -> s { stPersistLoadedFileCache = x }

lensTopLevelModuleNames :: Lens' PersistentTCState (BiMap RawTopLevelModuleName ModuleNameHash)
lensTopLevelModuleNames f s =
  f (stPersistentTopLevelModuleNames s) <&> \ x -> s { stPersistentTopLevelModuleNames = x }

-- ** Components of 'PreScopeState'

lensPreFileId :: Lens' PreScopeState (Strict.Maybe FileId)
lensPreFileId f s = f (stPreFileId s) <&> \x -> s { stPreFileId = x }

lensPreTokens :: Lens' PreScopeState HighlightingInfo
lensPreTokens f s = f (stPreTokens s) <&> \ x -> s { stPreTokens = x }

lensPreNonCachedWarningInfo :: Lens' PreScopeState HighlightingInfo
lensPreNonCachedWarningInfo f s =
  f (stPreNonCachedWarningInfo s) <&> \ x -> s { stPreNonCachedWarningInfo = x }

lensImports :: Lens' PreScopeState Signature
lensImports f s = f (stPreImports s) <&> \ x -> s { stPreImports = x }

lensImportedModules :: Lens' PreScopeState ImportedModules
lensImportedModules f s = f (stPreImportedModules s) <&> \ x -> s { stPreImportedModules = x }

lensImportedModulesTransitive :: Lens' PreScopeState ImportedModules
lensImportedModulesTransitive f s = f (stPreImportedModulesTransitive s) <&> \ x -> s { stPreImportedModulesTransitive = x }

lensVisitedModules :: Lens' PreScopeState VisitedModules
lensVisitedModules f s = f (stPreVisitedModules s ) <&> \ x -> s { stPreVisitedModules = x }

lensScope :: Lens' PreScopeState ScopeInfo
lensScope f s = f (stPreScope s ) <&> \ x -> s { stPreScope = x }

lensPatternSyns :: Lens' PreScopeState A.PatternSynDefns
lensPatternSyns f s = f (stPrePatternSyns s ) <&> \ x -> s { stPrePatternSyns = x }

lensPatternSynImports :: Lens' PreScopeState A.PatternSynDefns
lensPatternSynImports f s = f (stPrePatternSynImports s ) <&> \ x -> s { stPrePatternSynImports = x }

lensGeneralizedVars :: Lens' PreScopeState (Strict.Maybe (Set QName))
lensGeneralizedVars f s = f (stPreGeneralizedVars s ) <&> \ x -> s { stPreGeneralizedVars = x }

instance LensPragmaOptions PreScopeState where
  {-# INLINE lensPragmaOptions #-}
  lensPragmaOptions = \f s -> f (stPrePragmaOptions s ) <&> \ x -> s { stPrePragmaOptions = x }

lensImportedBuiltins :: Lens' PreScopeState BuiltinThings
lensImportedBuiltins f s = f (stPreImportedBuiltins s ) <&> \ x -> s { stPreImportedBuiltins = x }

lensFreshInteractionId :: Lens' PreScopeState InteractionId
lensFreshInteractionId f s = f (stPreFreshInteractionId s ) <&> \ x -> s { stPreFreshInteractionId = x }

lensImportedUserWarnings :: Lens' PreScopeState UserWarnings
lensImportedUserWarnings f s = f (stPreImportedUserWarnings s ) <&> \ x -> s { stPreImportedUserWarnings = x }

lensLocalUserWarnings :: Lens' PreScopeState UserWarnings
lensLocalUserWarnings f s = f (stPreLocalUserWarnings s ) <&> \ x -> s { stPreLocalUserWarnings = x }

lensWarningOnImport :: Lens' PreScopeState (Strict.Maybe Text)
lensWarningOnImport f s = f (stPreWarningOnImport s) <&> \ x -> s { stPreWarningOnImport = x }

lensImportedPartialDefs :: Lens' PreScopeState (Set QName)
lensImportedPartialDefs f s = f (stPreImportedPartialDefs s) <&> \ x -> s { stPreImportedPartialDefs = x }

lensLibCache :: Lens' PreScopeState LibCache
lensLibCache f s = f (stPreLibCache s) <&> \ x -> s { stPreLibCache = x }

lensImportedMetaStore :: Lens' PreScopeState RemoteMetaStore
lensImportedMetaStore f s = f (stPreImportedMetaStore s) <&> \x -> s { stPreImportedMetaStore = x }

lensCopiedNames :: Lens' PreScopeState (HashMap QName QName)
lensCopiedNames f s = f (stPreCopiedNames s) <&> \ x -> s { stPreCopiedNames = x }

lensNameCopies :: Lens' PreScopeState (HashMap QName (HashSet QName))
lensNameCopies f s = f (stPreNameCopies s) <&> \ x -> s { stPreNameCopies = x }

lensUnusedImportsState :: Lens' PreScopeState UnusedImportsState
lensUnusedImportsState f s = f (stPreUnusedImportsState s) <&> \ !x -> s { stPreUnusedImportsState = x }

{-# INLINE lensImportedDisplayForms #-}
lensImportedDisplayForms :: Lens' PreScopeState DisplayForms
lensImportedDisplayForms = \f s -> f (stPreImportedDisplayForms s) <&> \ x -> s {stPreImportedDisplayForms = x}


-- ** Components of PostScopeState

{-# INLINE lensCurrentModule #-}
lensCurrentModule :: Lens' PostScopeState (Strict.Maybe (Strict.Pair ModuleName TopLevelModuleName))
lensCurrentModule = \f s ->
  f (stPostCurrentModule $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostCurrentModule = x}}

{-# INLINE lensForeignCode #-}
lensForeignCode :: Lens' PostScopeState BackendForeignCode
lensForeignCode = \f s ->
  f (stPostForeignCode $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostForeignCode = x}}

{-# INLINE lensLocalPartialDefs #-}
lensLocalPartialDefs :: Lens' PostScopeState (Set QName)
lensLocalPartialDefs = \f s ->
  f (stPostLocalPartialDefs $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostLocalPartialDefs = x}}

{-# INLINE lensFreshNameId #-}
lensFreshNameId :: Lens' PostScopeState NameId
lensFreshNameId = \f s ->
  f (stPostFreshNameId $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostFreshNameId = x}}

{-# INLINE lensFreshOpaqueId #-}
lensFreshOpaqueId :: Lens' PostScopeState OpaqueId
lensFreshOpaqueId = \f s ->
  f (stPostFreshOpaqueId $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostFreshOpaqueId = x}}

{-# INLINE lensOpaqueBlocks #-}
lensOpaqueBlocks :: Lens' PostScopeState (Map OpaqueId OpaqueBlock)
lensOpaqueBlocks = \f s ->
  f (stPostOpaqueBlocks $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostOpaqueBlocks = x}}

{-# INLINE lensOpaqueIds #-}
lensOpaqueIds :: Lens' PostScopeState (Map QName OpaqueId)
lensOpaqueIds = \f s ->
  f (stPostOpaqueIds $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostOpaqueIds = x}}

{-# INLINE lensSyntaxInfo #-}
lensSyntaxInfo :: Lens' PostScopeState HighlightingInfo
lensSyntaxInfo = \f s ->
  f (stPostSyntaxInfo $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostSyntaxInfo = x}}

{-# INLINE lensDisambiguatedNames #-}
lensDisambiguatedNames :: Lens' PostScopeState DisambiguatedNames
lensDisambiguatedNames = \f s ->
  f (stPostDisambiguatedNames $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostDisambiguatedNames = x}}

{-# INLINE lensOpenMetaStore #-}
lensOpenMetaStore :: Lens' PostScopeState LocalMetaStore
lensOpenMetaStore = \f s ->
  f (stPostOpenMetaStore $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostOpenMetaStore = x}}

{-# INLINE lensSolvedMetaStore #-}
lensSolvedMetaStore :: Lens' PostScopeState LocalMetaStore
lensSolvedMetaStore = \f s ->
  f (stPostSolvedMetaStore $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostSolvedMetaStore = x}}

{-# INLINE lensInteractionPoints #-}
lensInteractionPoints :: Lens' PostScopeState InteractionPoints
lensInteractionPoints = \f s ->
  f (stPostInteractionPoints $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostInteractionPoints = x}}

{-# INLINE lensAwakeConstraints #-}
lensAwakeConstraints :: Lens' PostScopeState Constraints
lensAwakeConstraints = \f s ->
  f (stPostAwakeConstraints $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostAwakeConstraints = x}}

{-# INLINE lensSleepingConstraints #-}
lensSleepingConstraints :: Lens' PostScopeState Constraints
lensSleepingConstraints = \f s ->
  f (stPostSleepingConstraints $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostSleepingConstraints = x}}

{-# INLINE lensOccursCheckDefs #-}
lensOccursCheckDefs :: Lens' PostScopeState (Set QName)
lensOccursCheckDefs = \f s ->
  f (stPostOccursCheckDefs $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostOccursCheckDefs = x}}

{-# INLINE lensSignature #-}
lensSignature :: Lens' PostScopeState Signature
lensSignature = \f s ->
  f (stPostSignature $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostSignature = x}}

{-# INLINE lensModuleCheckpoints #-}
lensModuleCheckpoints :: Lens' PostScopeState ModuleCheckpoints
lensModuleCheckpoints = \f s ->
  f (stPostModuleCheckpoints $ stPostNamesCheckpoints s) <&> \ x -> s { stPostNamesCheckpoints = (stPostNamesCheckpoints s) {stPostModuleCheckpoints = x}}

{-# INLINE lensImportsDisplayForms #-}
lensImportsDisplayForms :: Lens' PostScopeState DisplayForms
lensImportsDisplayForms = \f s ->
  f (stPostImportsDisplayForms $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostImportsDisplayForms = x}}

{-# INLINE lensTemporaryInstances #-}
lensTemporaryInstances :: Lens' PostScopeState (Set QName)
lensTemporaryInstances = \f s ->
  f (stPostTemporaryInstances $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostTemporaryInstances = x}}

{-# INLINE lensConcreteNames #-}
lensConcreteNames :: Lens' PostScopeState ConcreteNames
lensConcreteNames = \f s ->
  f (stPostConcreteNames $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostConcreteNames = x}}

{-# INLINE lensStatistics #-}
lensStatistics :: Lens' PostScopeState Statistics
lensStatistics = \f s ->
  f (stPostStatistics $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostStatistics = x}}

{-# INLINE lensTCWarnings #-}
lensTCWarnings :: Lens' PostScopeState (Set TCWarning)
lensTCWarnings = \f s ->
  f (stPostTCWarnings $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostTCWarnings = x}}

{-# INLINE lensMutualBlocks #-}
lensMutualBlocks :: Lens' PostScopeState MutualBlocks
lensMutualBlocks = \f s ->
  f (stPostMutualBlocks $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostMutualBlocks = x}}

{-# INLINE lensLocalBuiltins #-}
lensLocalBuiltins :: Lens' PostScopeState BuiltinThings
lensLocalBuiltins = \f s ->
  f (stPostLocalBuiltins $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostLocalBuiltins = x}}

{-# INLINE lensFreshMetaId #-}
lensFreshMetaId :: Lens' PostScopeState MetaId
lensFreshMetaId = \f s ->
  f (stPostFreshMetaId $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostFreshMetaId = x}}

{-# INLINE lensFreshMutualId #-}
lensFreshMutualId :: Lens' PostScopeState MutualId
lensFreshMutualId = \f s ->
  f (stPostFreshMutualId $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostFreshMutualId = x}}

{-# INLINE lensFreshProblemId #-}
lensFreshProblemId :: Lens' PostScopeState ProblemId
lensFreshProblemId = \f s ->
  f (stPostFreshProblemId $ stPostMetaState s) <&> \ x -> s { stPostMetaState = (stPostMetaState s) {stPostFreshProblemId = x}}

{-# INLINE lensFreshCheckpointId #-}
lensFreshCheckpointId :: Lens' PostScopeState CheckpointId
lensFreshCheckpointId = \f s ->
  f (stPostFreshCheckpointId $ stPostNamesCheckpoints s) <&> \ x -> s { stPostNamesCheckpoints = (stPostNamesCheckpoints s) {stPostFreshCheckpointId = x}}

{-# INLINE lensFreshInt #-}
lensFreshInt :: Lens' PostScopeState Int
lensFreshInt = \f s ->
  f (stPostFreshInt $ stPostColdState s) <&> \ x -> s { stPostColdState = (stPostColdState s) {stPostFreshInt = x}}


-- Flags
----------------------------------------------------------------------------------------------------

{-# INLINE mkPostFlag #-}
mkPostFlag :: Int -> Lens' PostScopeState Bool
mkPostFlag i = \f s ->
  let old = getFlag i (stPostFlags (stPostColdState s)) in
  f old <&> \b ->
    -- avoiding copy on unchanged flags
    if b == old then s else
      s {stPostColdState = (stPostColdState s) {
       stPostFlags = setFlag i b (stPostFlags (stPostColdState s))}}

-- ^ Dirty when a constraint is added, used to prevent pointer update.
-- Currently unused.
{-# INLINE lensDirty #-}
lensDirty :: Lens' PostScopeState Bool
lensDirty = mkPostFlag 0

{-# INLINE lensAreWeCaching #-}
lensAreWeCaching :: Lens' PostScopeState Bool
lensAreWeCaching = mkPostFlag 1

{-# INLINE lensPostponeInstanceSearch #-}
lensPostponeInstanceSearch :: Lens' PostScopeState Bool
lensPostponeInstanceSearch = mkPostFlag 2

{-# INLINE lensConsideringInstance #-}
lensConsideringInstance :: Lens' PostScopeState Bool
lensConsideringInstance = mkPostFlag 3

-- | Should we instantiate away blocking metas?
--   This can produce ill-typed terms but they are often more readable. See issue #3606.
--   Best set to True only for calls to pretty*/reify to limit unwanted reductions.
{-# INLINE lensInstantiateBlocking #-}
lensInstantiateBlocking :: Lens' PostScopeState Bool
lensInstantiateBlocking = mkPostFlag 4

{-# INLINE lensInstanceHack #-}
-- ^ Is this a context where we should always try every possible
-- instance candidate? Used to support "inert improvement", see
-- @shouldBlockOverlap@ in InstanceArguments.
lensInstanceHack :: Lens' PostScopeState Bool
lensInstanceHack = mkPostFlag 5


-- * @st@-prefixed lenses
------------------------------------------------------------------------

-- ** Persistent state

stLoadedFileCache :: Lens' TCState (Maybe LoadedFileCache)
stLoadedFileCache = lensPersistentState . lensLoadedFileCache . Strict.lensMaybeLazy

stTopLevelModuleNames :: Lens' TCState (BiMap RawTopLevelModuleName ModuleNameHash)
stTopLevelModuleNames = lensPersistentState . lensTopLevelModuleNames

-- ** Pre scope state

stFileId :: Lens' TCState (Strict.Maybe FileId)
stFileId = lensPreScopeState . lensPreFileId

stTokens :: Lens' TCState HighlightingInfo
stTokens = lensPreScopeState . lensPreTokens

stNonCachedWarningInfo :: Lens' TCState HighlightingInfo
stNonCachedWarningInfo = lensPreScopeState . lensPreNonCachedWarningInfo

stImports :: Lens' TCState Signature
stImports = lensPreScopeState . lensImports

stImportedModules :: Lens' TCState ImportedModules
stImportedModules = lensPreScopeState . lensImportedModules

stImportedModulesTransitive :: Lens' TCState ImportedModules
stImportedModulesTransitive = lensPreScopeState . lensImportedModulesTransitive

stImportedModulesAndTransitive ::
  Lens' TCState (ImportedModules, ImportedModules)
stImportedModulesAndTransitive
  = lensProduct stImportedModules stImportedModulesTransitive

lensModuleToSource :: Lens' SessionState ModuleToSource
lensModuleToSource = lensProduct lensFileDict lensModuleToSourceId . lensPairModuleToSource

stVisitedModules :: Lens' TCState VisitedModules
stVisitedModules = lensPreScopeState . lensVisitedModules

stScope :: Lens' TCState ScopeInfo
stScope = lensPreScopeState . lensScope

stPatternSyns :: Lens' TCState A.PatternSynDefns
stPatternSyns = lensPreScopeState . lensPatternSyns

stPatternSynImports :: Lens' TCState A.PatternSynDefns
stPatternSynImports = lensPreScopeState . lensPatternSynImports

stGeneralizedVars :: Lens' TCState (Maybe (Set QName))
stGeneralizedVars = lensPreScopeState . lensGeneralizedVars . Strict.lensMaybeLazy

instance LensPragmaOptions TCState where
  {-# inline lensPragmaOptions #-}
  lensPragmaOptions = lensPreScopeState . lensPragmaOptions

stPragmaOptions :: Lens' TCState PragmaOptions
stPragmaOptions = lensPragmaOptions

stImportedBuiltins :: Lens' TCState BuiltinThings
stImportedBuiltins = lensPreScopeState . lensImportedBuiltins

stForeignCode :: Lens' TCState BackendForeignCode
stForeignCode = lensPostScopeState . lensForeignCode

stFreshInteractionId :: Lens' TCState InteractionId
stFreshInteractionId = lensPreScopeState . lensFreshInteractionId

stImportedUserWarnings :: Lens' TCState UserWarnings
stImportedUserWarnings = lensPreScopeState . lensImportedUserWarnings

stLocalUserWarnings :: Lens' TCState UserWarnings
stLocalUserWarnings = lensPreScopeState . lensLocalUserWarnings

getUserWarnings :: ReadTCState m => m UserWarnings
getUserWarnings = do
  iuw <- useR stImportedUserWarnings
  luw <- useR stLocalUserWarnings
  return $ iuw `Map.union` luw

stWarningOnImport :: Lens' TCState (Maybe Text)
stWarningOnImport = lensPreScopeState . lensWarningOnImport . Strict.lensMaybeLazy

stImportedPartialDefs :: Lens' TCState (Set QName)
stImportedPartialDefs = lensPreScopeState . lensImportedPartialDefs

stLibCache :: Lens' TCState LibCache
stLibCache = lensPreScopeState . lensLibCache

stImportedMetaStore :: Lens' TCState RemoteMetaStore
stImportedMetaStore = lensPreScopeState . lensImportedMetaStore

stCopiedNames :: Lens' TCState (HashMap QName QName)
stCopiedNames = lensPreScopeState . lensCopiedNames

stNameCopies :: Lens' TCState (HashMap QName (HashSet QName))
stNameCopies = lensPreScopeState . lensNameCopies

stImportedDisplayForms :: Lens' TCState DisplayForms
stImportedDisplayForms = lensPreScopeState . lensImportedDisplayForms

stUnusedImportsState :: Lens' TCState UnusedImportsState
stUnusedImportsState = lensPreScopeState . lensUnusedImportsState

-- ** Post scope state

stLocalPartialDefs :: Lens' TCState (Set QName)
stLocalPartialDefs = lensPostScopeState . lensLocalPartialDefs

getPartialDefs :: ReadTCState m => m (Set QName)
getPartialDefs = do
  ipd <- useR stImportedPartialDefs
  lpd <- useR stLocalPartialDefs
  return $ ipd `Set.union` lpd

stFreshNameId :: Lens' TCState NameId
stFreshNameId = lensPostScopeState . lensFreshNameId

stFreshOpaqueId :: Lens' TCState OpaqueId
stFreshOpaqueId = lensPostScopeState . lensFreshOpaqueId

stOpaqueBlocks :: Lens' TCState (Map OpaqueId OpaqueBlock)
stOpaqueBlocks = lensPostScopeState . lensOpaqueBlocks

stOpaqueIds :: Lens' TCState (Map QName OpaqueId)
stOpaqueIds = lensPostScopeState . lensOpaqueIds

stInstanceHack :: Lens' TCState Bool
stInstanceHack = lensPostScopeState . lensInstanceHack

stSyntaxInfo :: Lens' TCState HighlightingInfo
stSyntaxInfo = lensPostScopeState . lensSyntaxInfo

stDisambiguatedNames :: Lens' TCState DisambiguatedNames
stDisambiguatedNames = lensPostScopeState . lensDisambiguatedNames

stOpenMetaStore :: Lens' TCState LocalMetaStore
stOpenMetaStore = lensPostScopeState . lensOpenMetaStore

stSolvedMetaStore :: Lens' TCState LocalMetaStore
stSolvedMetaStore = lensPostScopeState . lensSolvedMetaStore

stInteractionPoints :: Lens' TCState InteractionPoints
stInteractionPoints = lensPostScopeState . lensInteractionPoints

stAwakeConstraints :: Lens' TCState Constraints
stAwakeConstraints = lensPostScopeState . lensAwakeConstraints

stSleepingConstraints :: Lens' TCState Constraints
stSleepingConstraints = lensPostScopeState . lensSleepingConstraints

stDirty :: Lens' TCState Bool
stDirty = lensPostScopeState . lensDirty

stOccursCheckDefs :: Lens' TCState (Set QName)
stOccursCheckDefs = lensPostScopeState . lensOccursCheckDefs

stSignature :: Lens' TCState Signature
stSignature = lensPostScopeState . lensSignature

stRewriteRules :: Lens' TCState GlobalRewriteRuleMap
stRewriteRules = stSignature . sigRewriteRules

stModuleCheckpoints :: Lens' TCState ModuleCheckpoints
stModuleCheckpoints = lensPostScopeState . lensModuleCheckpoints

stImportsDisplayForms :: Lens' TCState DisplayForms
stImportsDisplayForms = lensPostScopeState . lensImportsDisplayForms

stWarningSet :: Lens' TCState (Set WarningName)
stWarningSet = stPragmaOptions . lensOptWarningMode . warningSet

stSingleWarning :: WarningName -> Lens' TCState Bool
stSingleWarning w = stPragmaOptions . lensOptWarningMode . lensSingleWarning w

stCurrentModule :: Lens' TCState (Strict.Maybe (Strict.Pair ModuleName TopLevelModuleName))
stCurrentModule = lensPostScopeState . lensCurrentModule

{-# INLINE stInstanceDefs #-}
stInstanceDefs :: Lens' TCState TempInstanceTable
stInstanceDefs = \f s ->
  f ( s ^. stSignature . sigInstances
    , stPostPendingInstances (stPostColdState (stPostScopeState s))
    )
  <&> \(!t, !x) ->
    set (stSignature . sigInstances) t
      (s { stPostScopeState = (stPostScopeState s) {
           stPostColdState = (stPostColdState (stPostScopeState s)){
               stPostPendingInstances = x }}})

stTemporaryInstances :: Lens' TCState (Set QName)
stTemporaryInstances = lensPostScopeState . lensTemporaryInstances

stConcreteNames :: Lens' TCState ConcreteNames
stConcreteNames = lensPostScopeState . lensConcreteNames

stStatistics :: Lens' TCState Statistics
stStatistics = lensPostScopeState . lensStatistics

stTCWarnings :: Lens' TCState (Set TCWarning)
stTCWarnings = lensPostScopeState . lensTCWarnings

stMutualBlocks :: Lens' TCState MutualBlocks
stMutualBlocks = lensPostScopeState . lensMutualBlocks

stLocalBuiltins :: Lens' TCState BuiltinThings
stLocalBuiltins = lensPostScopeState . lensLocalBuiltins

stFreshMetaId :: Lens' TCState MetaId
stFreshMetaId = lensPostScopeState . lensFreshMetaId

stFreshMutualId :: Lens' TCState MutualId
stFreshMutualId = lensPostScopeState . lensFreshMutualId

stFreshProblemId :: Lens' TCState ProblemId
stFreshProblemId = lensPostScopeState . lensFreshProblemId

stFreshCheckpointId :: Lens' TCState CheckpointId
stFreshCheckpointId = lensPostScopeState . lensFreshCheckpointId

stFreshInt :: Lens' TCState Int
stFreshInt = lensPostScopeState . lensFreshInt

-- | use @areWeCaching@ from the Caching module instead.
stAreWeCaching :: Lens' TCState Bool
stAreWeCaching = lensPostScopeState . lensAreWeCaching

stPostponeInstanceSearch :: Lens' TCState Bool
stPostponeInstanceSearch = lensPostScopeState . lensPostponeInstanceSearch

stConsideringInstance :: Lens' TCState Bool
stConsideringInstance = lensPostScopeState . lensConsideringInstance

stInstantiateBlocking :: Lens' TCState Bool
stInstantiateBlocking = lensPostScopeState . lensInstantiateBlocking

stInstanceTree :: Lens' TCState (DiscrimTree QName)
stInstanceTree = stSignature . sigInstances . itableTree

stBuiltinThings :: TCState -> BuiltinThings
stBuiltinThings s = Map.unionWith unionBuiltin (s ^. stLocalBuiltins) (s ^. stImportedBuiltins)

-- | Union two 'Builtin's.
unionBuiltin :: Builtin a -> Builtin a -> Builtin a
unionBuiltin = curry $ \case
  (BuiltinRewriteRelations xs, BuiltinRewriteRelations ys) -> BuiltinRewriteRelations $ xs <> ys
  (x, _) -> x


-- * Fresh things
------------------------------------------------------------------------

class Enum i => HasFresh i where
    freshLens :: Lens' TCState i
    nextFresh' :: i -> i
    nextFresh' = succ

{-# INLINE nextFresh #-}
nextFresh :: HasFresh i => TCState -> (i, TCState)
nextFresh s =
  let !c = s ^. freshLens
      !next = set freshLens (nextFresh' c) s
  in (c, next)

class Monad m => MonadFresh i m where
  fresh :: m i

  default fresh :: (MonadTrans t, MonadFresh i n, t n ~ m) => m i
  fresh = lift fresh

instance MonadFresh i m => MonadFresh i (ExceptT e m)
instance MonadFresh i m => MonadFresh i (MaybeT m)
instance MonadFresh i m => MonadFresh i (ReaderT r m)
instance MonadFresh i m => MonadFresh i (StateT s m)
instance (MonadFresh i m, Monoid w) => MonadFresh i (WriterT w m)
instance MonadFresh i m => MonadFresh i (ListT m)
instance MonadFresh i m => MonadFresh i (IdentityT m)

instance HasFresh i => MonadFresh i TCM where
  fresh = do
        !s <- getTC
        let (!c , !s') = nextFresh s
        putTC s'
        return c
  {-# INLINE fresh #-}

instance HasFresh MetaId where
  freshLens = stFreshMetaId

instance HasFresh MutualId where
  freshLens = stFreshMutualId

instance HasFresh InteractionId where
  freshLens = stFreshInteractionId

instance HasFresh NameId where
  freshLens = stFreshNameId
  -- nextFresh increments the current fresh name by 2 so @NameId@s used
  -- before caching starts do not overlap with the ones used after.
  nextFresh' = succ . succ

instance HasFresh OpaqueId where
  freshLens = stFreshOpaqueId

instance HasFresh Int where
  freshLens = stFreshInt

instance HasFresh ProblemId where
  freshLens = stFreshProblemId

newtype CheckpointId = CheckpointId Int
  deriving (Eq, Ord, Enum, Real, Integral, Num, NFData)

instance Show CheckpointId where
  show (CheckpointId n) = show n

instance Pretty CheckpointId where
  pretty (CheckpointId n) = pretty n

instance HasFresh CheckpointId where
  freshLens = stFreshCheckpointId

freshName :: MonadFresh NameId m => Range -> String -> m Name
freshName r s = do
  i <- fresh
  return $ mkName r i s

freshNoName :: MonadFresh NameId m => Range -> m Name
freshNoName r =
    do  i <- fresh
        return $ makeName i (C.NoName noRange i) r noFixity' False

freshNoName_ :: MonadFresh NameId m => m Name
freshNoName_ = freshNoName noRange

freshRecordName :: MonadFresh NameId m => m Name
freshRecordName = do
  i <- fresh
  return $ makeName i (C.setNotInScope $ C.simpleName "r") noRange noFixity' True

-- | Create a fresh name from @a@.
class FreshName a where
  freshName_ :: MonadFresh NameId m => a -> m Name

instance FreshName (Range, String) where
  freshName_ = uncurry freshName

instance FreshName String where
  freshName_ = freshName noRange

instance FreshName Range where
  freshName_ = freshNoName

instance FreshName () where
  freshName_ () = freshNoName_

instance FreshName Name where
  freshName_ (Name _ con can bs fix rn) = do
    i <- fresh
    pure $ Name i con can bs fix rn

instance FreshName C.Name where
  freshName_ c = do
    i <- fresh
    pure $ Name i c c noRange noFixity' False

----------------------------------------------------------------------------------------------------
-- * Module Checkpoints
--
-- During the course of typechecking, we often need to bounce between wildly
-- different contexts. To do this, we need to have access to a substitution
-- that describes how our current context was built. This is handled internally
-- via __checkpoints__. These are unique identifiers that index into a map
-- @'envCheckpoints'@ that translates @'CheckpointId'@s into @'Substitution'@s,
-- which allows us to cheaply look up the substitution that describes how to
-- enter some other context.
--
-- Agda also uses checkpoints to manage parameterised module telescopes.
-- This is a natural choice: we've already got a map of substitutions
-- in the typing environment, so if we are able to associate every module name
-- to a checkpoint, we can re-use this machinery to store substitutions
-- @Γ ⊢ ρ : Δm@ that map our current context @Γ@ into a module parameter
-- telescope @Δm@ for some module @m@.
--
-- However, things get a bit tricky when we enter and leave modules.
-- Consider the following code:
--
-- > module M1 (A : Set) where
-- >   module M2 (ff : ⊥) where
-- >     x : Nat
-- >     x = ... -- Typechecking here
-- >   ...
--
-- When we are typechecking the RHS of @x@, the substitution associated to
-- @M2@ ought to be a checkpoint pointing to the identity substitution
--
-- > A : Set, ff : ⊥ ⊢ A, ff : (A : Set, ff : ⊥).
--
-- Things only get tricky when we finish typechecking the body of @M2@, and
-- re-enter the outer module @M1@. When we are back in the body of @M1@, our
-- ambient context no longer contains a @ff : ⊥@, and the checkpoint associated to
-- @M2@ needs to point to:
--
-- > A : Set ⊢ A : (A : Set).
--
-- To manage this, we keep track of a stack that associates a set of @'ModuleName's@ to
-- a single @'CheckPointId'@. This makes it relatively efficient to determine when
-- we should update the checkpoint of a group of modules. Checkpoint ids are allocated
-- monotonically, so whenever a checkpoint goes out of scope, we can do batch updates of
-- checkpoint ids by walking back along the stack of module names until we hit the checkpoint
-- we are looking for.
----------------------------------------------------------------------------------------------------

-- | A stack of module checkpoints for the current module.
--
--   We use a hand-rolled stack over a list so that we can @UNPACK@ the @CheckpointId@
--   and make all the fields strict.
data ModuleCheckpoints
  = ModuleCheckpointsTop
  -- ^ We are in a top-level module, so we don't need to worry about checkpoints.
  | ModuleCheckpointsSection !ModuleCheckpoints !(Set ModuleName) {-# UNPACK #-} !CheckpointId
  -- ^ A group of modules that all share a single checkpoint.
  deriving (Generic)

-- All fields of @ModuleCheckpoints@ are strict, so we only need to force the outermost constructor.
instance NFData ModuleCheckpoints where
  rnf ModuleCheckpointsTop = ()
  rnf (ModuleCheckpointsSection _ _ _) = ()

instance Pretty ModuleCheckpoints where
  pretty (ModuleCheckpointsTop) = "[]"
  pretty (ModuleCheckpointsSection mchkpts mnames chkpt) =
    (pretty mchkpts <> comma) <+> parens (pretty mnames <+> colon <+> pretty chkpt)

----------------------------------------------------------------------------------------------------
-- * Associating concrete names to an abstract name
----------------------------------------------------------------------------------------------------

-- | A monad that has read and write access to the stConcreteNames
--   part of the TCState. Basically, this is a synonym for `MonadState
--   ConcreteNames m` (which cannot be used directly because of the
--   limitations of Haskell's typeclass system).
class Monad m => MonadStConcreteNames m where
  runStConcreteNames :: StateT ConcreteNames m a -> m a

  useConcreteNames :: m ConcreteNames
  useConcreteNames = runStConcreteNames get

  modifyConcreteNames :: (ConcreteNames -> ConcreteNames) -> m ()
  modifyConcreteNames = runStConcreteNames . modify

instance MonadStConcreteNames TCM where
  runStConcreteNames m =
    ifImpureConv (stateTCLensM stConcreteNames $ runStateT m) $ do
      concNames <- useR stConcreteNames
      evalStateT m concNames

-- | The concrete names get lost in case of an exception.
instance MonadStConcreteNames m => MonadStConcreteNames (ExceptT e m) where
  runStConcreteNames m = ExceptT $ runStConcreteNames $ StateT $ \ ns -> do
    runExceptT (runStateT m ns) <&> \case
      Left e         -> (Left e, mempty)
      Right (x, ns') -> (Right x, ns')

instance MonadStConcreteNames m => MonadStConcreteNames (IdentityT m) where
  runStConcreteNames m = IdentityT $ runStConcreteNames $ StateT $ runIdentityT . runStateT m

instance MonadStConcreteNames m => MonadStConcreteNames (MaybeT m) where
  runStConcreteNames m = MaybeT $ runStConcreteNames $ StateT $ \ ns -> do
    runMaybeT (runStateT m ns) <&> \case
      Nothing       -> (Nothing, mempty)
      Just (x, ns') -> (Just x, ns')

instance MonadStConcreteNames m => MonadStConcreteNames (ReaderT r m) where
  runStConcreteNames m = ReaderT $ runStConcreteNames . StateT . flip (runReaderT . runStateT m)

instance MonadStConcreteNames m => MonadStConcreteNames (StateT s m) where
  runStConcreteNames m = StateT $ \s -> runStConcreteNames $ StateT $ \ns -> do
    ((x,ns'),s') <- runStateT (runStateT m ns) s
    return ((x,s'),ns')

instance (MonadStConcreteNames m, Monoid w) => MonadStConcreteNames (WriterT w m) where
  runStConcreteNames m = writerT $ runStConcreteNames $ StateT $ \ ns -> do
    ((x,ns'),w) <- runWriterT $ runStateT m ns
    return ((x,w),ns')

----------------------------------------------------------------------------------------------------
-- * File handling
----------------------------------------------------------------------------------------------------

instance GetFileId FileDictWithBuiltins where
  getFileId = getFileId . fileDictBuilder

instance GetIdFile FileDictWithBuiltins where
  getIdFile = getIdFile . fileDictBuilder

-- | Get the file name of a 'SourceFile'.

srcFilePath :: MonadFileId m => SourceFile -> m AbsolutePath
srcFilePath (SourceFile fi) = fileFromId fi

-- | Get make a 'SourceFile' from a file name.
srcFromPath :: MonadFileId m => AbsolutePath -> m SourceFile
srcFromPath p = SourceFile <$> idFromFile p

instance Pretty ModuleToSource where
  pretty (ModuleToSource dict mods) = vcat
    [ hsep [ "-", pretty m, "->", pretty $ getIdFile dict i ]
    | (m, SourceFile i) <- Map.toList mods
    ]

-- | Lookup the path of a top level module name, which must be a known one.

topLevelModuleFilePath :: HasCallStack => ModuleToSource -> TopLevelModuleName -> AbsolutePath
topLevelModuleFilePath (ModuleToSource dict m2s) m =
  getIdFile dict $ srcFileId $ Map.findWithDefault __IMPOSSIBLE__ m m2s

----------------------------------------------------------------------------------------------------
-- * Interface
----------------------------------------------------------------------------------------------------


-- | Distinguishes between type-checked and scope-checked interfaces
--   when stored in the map of `VisitedModules`.
data ModuleCheckMode
  = ModuleScopeChecked
  | ModuleTypeChecked
  deriving (Eq, Ord, Bounded, Enum, Show, Generic)


data ModuleInfo = ModuleInfo
  { miInterface  :: Interface
  , miWarnings   :: Set TCWarning
    -- ^ Warnings were encountered when the module was type checked.
    --   These might include warnings not stored in the interface itself,
    --   specifically unsolved interaction metas.
    --   See "Agda.Interaction.Imports"
  , miIsBuiltin  :: !(Maybe IsBuiltinModule)
    -- ^ 'True' if the module is a primitive module, which should always
    -- be importable.
  , miMode       :: ModuleCheckMode
    -- ^ The `ModuleCheckMode` used to create the `Interface`
  , miSourceFile :: SourceFile
    -- ^ The file belonging to the module.
  , miSourceModificationTime :: !UTCTime
    -- ^ The modification time of the source file when we parsed
    --   it.
  }
  deriving Generic

type VisitedModules = Map TopLevelModuleName ModuleInfo
type DecodedModules = Map TopLevelModuleName ModuleInfo

data ForeignCode = ForeignCode Range String
  deriving (Show, Generic)

-- | Foreign code fragments are stored in reversed order to support efficient appending:
--   head points to the latest pragma in module.
newtype ForeignCodeStack = ForeignCodeStack
  { getForeignCodeStack :: [ForeignCode]
  } deriving (Show, Generic, NFData)

data Interface = Interface
  { iSourceHash      :: !Hash
    -- ^ Hash of the source code.
  , iSource          :: TL.Text
    -- ^ The source code. The source code is stored so that the HTML
    -- and LaTeX backends can generate their output without having to
    -- re-read the (possibly out of date) source code.
  , iFileType        :: FileType
    -- ^ Source file type, determined from the file extension
  , iImportedModules :: [(TopLevelModuleName, Hash)]
    -- ^ Imported modules and their hashes.
  , iModuleName      :: ModuleName
    -- ^ Module name of this interface.
  , iTopLevelModuleName :: TopLevelModuleName
    -- ^ The module's top-level module name.
  , iScope           :: Map ModuleName Scope
    -- ^ Scope defined by this module.
    --
    --   Andreas, AIM XX: Too avoid duplicate serialization, this field is
    --   not serialized, so if you deserialize an interface, @iScope@
    --   will be empty.
    --   But 'constructIScope' constructs 'iScope' from 'iInsideScope'.
  , iInsideScope     :: ScopeInfo
    -- ^ Scope after we loaded this interface.
    --   Used in 'Agda.Interaction.BasicOps.AtTopLevel'
    --   and     'Agda.Interaction.CommandLine.interactionLoop'.
  , iSignature       :: Signature
  , iMetaBindings    :: RemoteMetaStore
    -- ^ Instantiations for meta-variables that come from this module.
  , iDisplayForms    :: DisplayForms
    -- ^ Display forms added for imported identifiers.
  , iUserWarnings    :: UserWarnings
    -- ^ User warnings for imported identifiers
  , iImportWarning   :: Maybe Text
    -- ^ Whether this module should raise a warning when imported
  , iBuiltin         :: BuiltinThings' (PrimitiveId, QName)
  , iForeignCode     :: Map BackendName ForeignCodeStack
  , iHighlighting    :: HighlightingInfo
  , iDefaultPragmaOptions :: [OptionsPragma]
    -- ^ Pragma options set in library files.
  , iFilePragmaOptions    :: [OptionsPragma]
    -- ^ Pragma options set in the file.
  , iOptionsUsed     :: PragmaOptions
    -- ^ Options/features used when checking the file (can be different
    --   from options set directly in the file).
  , iPatternSyns     :: A.PatternSynDefns
  , iWarnings        :: Set TCWarning
  , iPartialDefs     :: Set QName
  , iOpaqueBlocks    :: Map OpaqueId OpaqueBlock
  , iOpaqueNames     :: Map QName OpaqueId
  }
  deriving (Show, Generic)

instance Pretty Interface where
  pretty (Interface
            sourceH source fileT importedM moduleN topModN scope insideS
            signature metas display userwarn importwarn builtin
            foreignCode highlighting libPragmaO filePragmaO oUsed
            patternS warnings partialdefs oblocks onames) =

    hang "Interface" 2 $ vcat
      [ "source hash:"         <+> (pretty . show) sourceH
      , "source:"              $$  nest 2 (text $ TL.unpack source)
      , "file type:"           <+> (pretty . show) fileT
      , "imported modules:"    <+> (pretty . show) importedM
      , "module name:"         <+> pretty moduleN
      , "top-level module name:" <+> pretty topModN
      , "scope:"               <+> (pretty . show) scope
      , "inside scope:"        <+> (pretty . show) insideS
      , "signature:"           <+> (pretty . show) signature
      , "meta-variables:"      <+> (pretty . show) metas
      , "display:"             <+> (pretty . show) display
      , "user warnings:"       <+> (pretty . show) userwarn
      , "import warning:"      <+> (pretty . show) importwarn
      , "builtin:"             <+> (pretty . show) builtin
      , "Foreign code:"        <+> (pretty . show) foreignCode
      , "highlighting:"        <+> (pretty . show) highlighting
      , "library pragma options:" <+> (pretty . show) libPragmaO
      , "file pragma options:" <+> (pretty . show) filePragmaO
      , "options used:"        <+> (pretty . show) oUsed
      , "pattern syns:"        <+> (pretty . show) patternS
      , "warnings:"            <+> (pretty . show) warnings
      , "partial definitions:" <+> (pretty . show) partialdefs
      , "opaque blocks:"       <+> pretty oblocks
      , "opaque names"         <+> pretty onames
      ]

-- | Combines the source hash and the (full) hashes of the imported modules.
iFullHash :: Interface -> Hash
iFullHash i = combineHashes $ iSourceHash i : List.map snd (iImportedModules i)

-- | A lens for the 'iSignature' field of the 'Interface' type.

intSignature :: Lens' Interface Signature
intSignature f i = f (iSignature i) <&> \s -> i { iSignature = s }

----------------------------------------------------------------------------------------------------
-- ** Closure
----------------------------------------------------------------------------------------------------

data Closure a = Closure
  { clSignature         :: Signature
  , clEnv               :: TCEnv
  , clScope             :: ScopeInfo
  , clModuleCheckpoints :: ModuleCheckpoints
  , clValue             :: a
  }
    deriving (Functor, Foldable, Generic)

instance Show a => Show (Closure a) where
  show cl = "Closure { clValue = " ++ show (clValue cl) ++ " }"

instance HasRange a => HasRange (Closure a) where
  getRange = getRange . clValue

class LensClosure b a | b -> a where
  lensClosure :: Lens' b (Closure a)

instance LensClosure (Closure a) a where
  lensClosure = id

instance LensTCEnv (Closure a) where
  lensTCEnv f cl = (f $! clEnv cl) <&> \ env -> cl { clEnv = env }

{-# SPECIALIZE buildClosure :: a -> TCM (Closure a)  #-}
buildClosure :: (MonadTCEnv m, ReadTCState m) => a -> m (Closure a)
buildClosure x = do
    env   <- askTC
    sig   <- useR stSignature
    scope <- useR stScope
    cps   <- useR stModuleCheckpoints
    return $ Closure sig env scope cps x

----------------------------------------------------------------------------------------------------
-- ** Constraints
----------------------------------------------------------------------------------------------------

type Constraints = [ProblemConstraint]

data ProblemConstraint = PConstr
  { constraintProblems  :: Set ProblemId
  , constraintUnblocker :: Blocker
  , theConstraint       :: Closure Constraint
  }
  deriving (Show, Generic)

instance HasRange ProblemConstraint where
  getRange = getRange . theConstraint

-- | Why are we performing a modality check?
data WhyCheckModality
  = ConstructorType
  -- ^ Because --without-K is enabled, so the types of data constructors
  -- must be usable at the context's modality.
  | IndexedClause
  -- ^ Because --without-K is enabled, so the result type of clauses
  -- must be usable at the context's modality.
  | IndexedClauseArg Name Name
  -- ^ Because --without-K is enabled, so any argument (second name)
  -- which mentions a dotted argument (first name) must have a type
  -- which is usable at the context's modality.
  | GeneratedClause
  -- ^ Because we double-check the --cubical=compatible clauses. This is
  -- an internal error!
  deriving (Show, Generic)

data Constraint
  = ValueCmp Comparison CompareAs Term Term
  | ValueCmpOnFace Comparison Term Type Term Term
  | ElimCmp [Polarity] [IsForced] Type Term [Elim] [Elim]
  | SortCmp Comparison Sort Sort
  | LevelCmp Comparison Level Level
--  | ShortCut MetaId Term Type
--    -- ^ A delayed instantiation.  Replaces @ValueCmp@ in 'postponeTypeCheckingProblem'.
  | HasBiggerSort Sort
  | HasPTSRule (Dom Type) (Abs Sort)
  | CheckDataSort QName Sort
    -- ^ Check that the sort 'Sort' of data type 'QName' admits data/record types.
    -- E.g., sorts @IUniv@, @SizeUniv@ etc. do not admit such constructions.
    -- See 'Agda.TypeChecking.Rules.Data.checkDataSort'.
  | CheckMetaInst MetaId
  | CheckType Type
  | UnBlock MetaId
    -- ^ Meta created for a term blocked by a postponed type checking problem or unsolved
    --   constraints. The 'MetaInstantiation' for the meta (when unsolved) is either 'BlockedConst'
    --   or 'PostponedTypeCheckingProblem'.
  | IsEmpty Range (Dom Type)
    -- ^ The range is the one of the absurd pattern.
  | CheckSizeLtSat Term
    -- ^ Check that the 'Term' is either not a SIZELT or a non-empty SIZELT.
  | FindInstance Range MetaId (Maybe [Candidate])
    -- ^ the second argument is the instance argument and the third one is dhe list of candidates
    --   (or Nothing if we haven’t determined the list of candidates yet)
  | ResolveInstanceHead KwRange QName
    -- ^ Resolve the head symbol of the type that the given instance targets
    --   The 'KwRange' is the range of the @instance@ keyword.
  | CheckFunDef A.DefInfo QName [A.Clause] TCErr
    -- ^ Last argument is the error causing us to postpone.
  | UnquoteTactic Term Term Type
    -- ^ First argument is computation and the others are hole and goal type.
  | CheckLockedVars Term Type (Arg Term) Type
    -- ^ @CheckLockedVars t ty lk lk_ty@ with @t : ty@, @lk : lk_ty@ and @t lk@ well-typed.
  | UsableAtModality WhyCheckModality (Maybe Sort) Modality Term
    -- ^ Is the term usable at the given modality?
    -- This check should run if the @Sort@ is @Nothing@ or @isFibrant@.
  | RewConstraint LocalEquation
    -- ^ Does the local rewrite rule hold definitionally at the call-site?
    --   Essentially a 'ValueCmp' but with a more specific error message
  deriving (Show, Generic)

-- It's important to have a proper range for constraints that can remain unsolved
-- without a corresponding unsolved meta to point to the location of the constraint.
instance HasRange Constraint where
  getRange (IsEmpty r t)         = r
  getRange (FindInstance r _ _)  = r
  getRange ValueCmp{}            = noRange
  getRange ElimCmp{}             = noRange
  getRange SortCmp{}             = noRange
  getRange LevelCmp{}            = noRange
  getRange UnBlock{}             = noRange
  getRange ValueCmpOnFace{}      = noRange
  getRange HasBiggerSort{}       = noRange
  getRange HasPTSRule{}          = noRange
  getRange CheckDataSort{}       = noRange
  getRange CheckMetaInst{}       = noRange
  getRange CheckType{}           = noRange
  getRange CheckSizeLtSat{}      = noRange
  getRange CheckFunDef{}         = noRange
  getRange ResolveInstanceHead{} = noRange
  getRange UnquoteTactic{}       = noRange
  getRange CheckLockedVars{}     = noRange
  getRange UsableAtModality{}    = noRange
  getRange RewConstraint{}       = noRange

instance Free Constraint where
  freeVars c = expand \ret -> case c of
    ValueCmp _ t u v            -> ret $ freeVars (t, u, v)
    ValueCmpOnFace _ p t u v    -> ret $ freeVars (p, t, u, v)
    ElimCmp _ _ t u es es'      -> ret $ freeVars (t, u, es, es')
    SortCmp _ s s'              -> ret $ freeVars (s, s')
    LevelCmp _ l l'             -> ret $ freeVars (l, l')
    UnBlock _                   -> ret $ mempty
    IsEmpty _ t                 -> ret $ freeVars t
    CheckSizeLtSat u            -> ret $ freeVars u
    FindInstance _ _ cs         -> ret $ freeVars cs
    ResolveInstanceHead _ _     -> ret $ mempty
    CheckFunDef{}               -> ret $ mempty
    HasBiggerSort s             -> ret $ freeVars s
    HasPTSRule a s              -> ret $ freeVars (a , s)
    CheckLockedVars a b c d     -> ret $ freeVars (a, b, c, d)
    UnquoteTactic t h g         -> ret $ freeVars (t, h, g)
    CheckDataSort _ s           -> ret $ freeVars s
    CheckMetaInst m             -> ret $ mempty
    CheckType t                 -> ret $ freeVars t
    UsableAtModality _ ms mod t -> ret $ freeVars (ms, t)
    RewConstraint e             -> ret $ freeVars e

{-# SPECIALIZE closed :: Constraint -> Bool #-}
{-# SPECIALIZE freeVarSet :: Constraint -> VarSet #-}

instance TermLike LocalEquation where
  foldTerm f (LocalEquation g t u a) = foldTerm f (g, t, u, a)

  traverseTermM f c = __IMPOSSIBLE__ -- Not yet implemented

instance TermLike Constraint where
  foldTerm f = \case
      ValueCmp _ t u v       -> foldTerm f (t, u, v)
      ValueCmpOnFace _ p t u v -> foldTerm f (p, t, u, v)
      ElimCmp _ _ t u es es' -> foldTerm f (t, u, es, es')
      LevelCmp _ l l'        -> foldTerm f (Level l, Level l')  -- Note wrapping as term, to ensure f gets to act on l and l'
      IsEmpty _ t            -> foldTerm f t
      CheckSizeLtSat u       -> foldTerm f u
      UnquoteTactic t h g    -> foldTerm f (t, h, g)
      SortCmp _ s1 s2        -> foldTerm f (Sort s1, Sort s2)   -- Same as LevelCmp case
      UnBlock _              -> mempty
      CheckLockedVars a b c d -> foldTerm f (a, b, c, d)
      FindInstance _ _ _     -> mempty
      ResolveInstanceHead _ _  -> mempty
      CheckFunDef{}          -> mempty
      HasBiggerSort s        -> foldTerm f s
      HasPTSRule a s         -> foldTerm f (a, Sort <$> s)
      CheckDataSort _ s      -> foldTerm f s
      CheckMetaInst m        -> mempty
      CheckType t            -> foldTerm f t
      UsableAtModality _ ms m t   -> foldTerm f (Sort <$> ms, t)
      RewConstraint e        -> foldTerm f e

  traverseTermM f c = __IMPOSSIBLE__ -- Not yet implemented

instance AllMetas Constraint

instance Pretty Comparison where
  pretty CmpEq  = "="
  pretty CmpLeq = "=<"

-- | An extension of 'Comparison' to @>=@.
data CompareDirection = DirEq | DirLeq | DirGeq
  deriving (Eq, Show)

instance Pretty CompareDirection where
  pretty = text . \case
    DirEq  -> "="
    DirLeq -> "=<"
    DirGeq -> ">="

-- | Embed 'Comparison' into 'CompareDirection'.
fromCmp :: Comparison -> CompareDirection
fromCmp CmpEq  = DirEq
fromCmp CmpLeq = DirLeq

-- | Flip the direction of comparison.
flipCmp :: CompareDirection -> CompareDirection
flipCmp DirEq  = DirEq
flipCmp DirLeq = DirGeq
flipCmp DirGeq = DirLeq

-- | Turn a 'Comparison' function into a 'CompareDirection' function.
--
--   Property: @dirToCmp f (fromCmp cmp) = f cmp@
dirToCmp :: (Comparison -> a -> a -> c) -> CompareDirection -> a -> a -> c
dirToCmp cont DirEq  = cont CmpEq
dirToCmp cont DirLeq = cont CmpLeq
dirToCmp cont DirGeq = flip $ cont CmpLeq

-- | We can either compare two terms at a given type, or compare two
--   types without knowing (or caring about) their sorts.
data CompareAs
  = AsTermsOf Type -- ^ @Type@ should not be @Size@.
                   --   But currently, we do not rely on this invariant.
  | AsSizes        -- ^ Replaces @AsTermsOf Size@.
  | AsTypes
  deriving (Show, Generic)

instance Free CompareAs where
  freeVars ca = expand \ret -> case ca of
    (AsTermsOf a) -> ret $ freeVars a
    AsSizes       -> ret $ mempty
    AsTypes       -> ret $ mempty

instance TermLike CompareAs where
  foldTerm f (AsTermsOf a) = foldTerm f a
  foldTerm f AsSizes       = mempty
  foldTerm f AsTypes       = mempty

  traverseTermM f = \case
    AsTermsOf a -> AsTermsOf <$> traverseTermM f a
    AsSizes     -> return AsSizes
    AsTypes     -> return AsTypes

instance AllMetas CompareAs

instance Pretty CompareAs where
  pretty (AsTermsOf a) = ":" <+> pretty a
  pretty AsSizes       = ":" <+> text "Size"
  pretty AsTypes       = empty

----------------------------------------------------------------------------------------------------
-- * Open things
----------------------------------------------------------------------------------------------------

-- | A thing tagged with the context it came from. Also keeps the substitution from previous
--   checkpoints. This lets us handle the case when an open thing was created in a context that we
--   have since exited. Remember which module it's from to make sure we don't get confused by
--   checkpoints from other files.
data Open a = OpenThing { openThingCheckpoint    :: CheckpointId
                        , openThingCheckpointMap :: Map CheckpointId Substitution
                        , openThingModule        :: ModuleNameHash
                        , openThing              :: a }
    deriving (Show, Functor, Foldable, Traversable, Generic)

instance Decoration Open where
  traverseF f (OpenThing cp env m x) = OpenThing cp env m <$> f x

instance Pretty a => Pretty (Open a) where
  prettyPrec p (OpenThing cp env _ x) = mparens (p > 9) $
    "OpenThing" <+> pretty cp <+> pretty (Map.toList env) <?> prettyPrec 10 x

----------------------------------------------------------------------------------------------------
-- * Judgements
--
-- Used exclusively for typing of meta variables.
----------------------------------------------------------------------------------------------------

-- | Parametrized since it is used without MetaId when creating a new meta.
data Judgement a
  = HasType
    { jMetaId     :: a
    , jComparison :: Comparison -- ^ are we checking (@CmpLeq@) or inferring (@CmpEq@) the type?
    , jMetaType   :: Type
    }
  | IsSort
    { jMetaId   :: a
    , jMetaType :: Type -- Andreas, 2011-04-26: type needed for higher-order sort metas
    }
  deriving (Show, Generic)

instance Pretty a => Pretty (Judgement a) where
    pretty (HasType a cmp t) = hsep [ pretty a, ":"    , pretty t ]
    pretty (IsSort  a t)     = hsep [ pretty a, ":sort", pretty t ]

------------------------------------------------------------------------------------------------------
-- ** Generalizable variables
------------------------------------------------------------------------------------------------------

data DoGeneralize
  = YesGeneralizeVar  -- ^ Generalize because it is a generalizable variable.
  | YesGeneralizeMeta -- ^ Generalize because it is a metavariable and
                      --   we're currently checking the type of a generalizable variable
                      --   (this should get the default modality).
  | NoGeneralize      -- ^ Don't generalize.
  deriving (Eq, Ord, Show, Generic)

-- | The value of a generalizable variable. This is created to be a
--   generalizable meta before checking the type to be generalized.
data GeneralizedValue = GeneralizedValue
  { genvalCheckpoint :: CheckpointId
  , genvalTerm       :: Term
  , genvalType       :: Type
  } deriving (Show, Generic)

----------------------------------------------------------------------------------------------------
-- ** Meta variables
----------------------------------------------------------------------------------------------------

-- | Information about local meta-variables.

data MetaVariable =
        MetaVar { mvInfo          :: MetaInfo
                , mvPriority      :: MetaPriority -- ^ some metavariables are more eager to be instantiated
                , mvPermutation   :: Permutation
                  -- ^ a metavariable doesn't have to depend on all variables
                  --   in the context, this "permutation" (on de Bruijn levels)
                  --   will throw away the ones it does not depend on
                , mvJudgement     :: Judgement MetaId
                , mvInstantiation :: MetaInstantiation
                , mvListeners     :: Set Listener -- ^ meta variables scheduled for eta-expansion but blocked by this one
                , mvFrozen        :: Frozen -- ^ are we past the point where we can instantiate this meta variable?
                , mvTwin          :: Maybe MetaId
                  -- ^ @Just m@ means that this meta-variable will be
                  -- equated to @m@ when the latter is unblocked. See
                  -- 'Agda.TypeChecking.MetaVars.blockTermOnProblem'.
                }
  deriving Generic

data Listener = EtaExpand MetaId
              | CheckConstraint Nat ProblemConstraint
  deriving Generic

instance Eq Listener where
  EtaExpand       x   == EtaExpand       y   = x == y
  CheckConstraint x _ == CheckConstraint y _ = x == y
  _ == _ = False

instance Ord Listener where
  EtaExpand       x   `compare` EtaExpand       y   = x `compare` y
  CheckConstraint x _ `compare` CheckConstraint y _ = x `compare` y
  EtaExpand{} `compare` CheckConstraint{} = LT
  CheckConstraint{} `compare` EtaExpand{} = GT

-- | Frozen meta variable cannot be instantiated by unification.
--   This serves to prevent the completion of a definition by its use
--   outside of the current block.
--   (See issues 118, 288, 399).
data Frozen
  = Frozen        -- ^ Do not instantiate.
  | Instantiable
    deriving (Eq, Show, Generic)

-- | Solution status of meta.
data MetaInstantiation
  = InstV Instantiation -- ^ Solved by 'Instantiation'.
  | OpenMeta MetaKind   -- ^ Unsolved (open to solutions).
  | BlockedConst Term   -- ^ Solved, but solution blocked by unsolved constraints.
  | PostponedTypeCheckingProblem (Closure TypeCheckingProblem)
      -- ^ Meta stands for value of the expression that is still to be type checked.
  deriving Generic

-- | Meta-variable instantiations.

data Instantiation = Instantiation
  { instTel :: [LamBinder]
    -- ^ The solution is abstracted over these free variables.
  , instBody :: Term
    -- ^ The body of the solution.
  }
  deriving (Show, Generic)

-- | Information about remote meta-variables.
--
-- Remote meta-variables are meta-variables originating in other
-- modules. These meta-variables are always instantiated. We do not
-- retain all the information about a local meta-variable when
-- creating an interface:
--
-- * The 'mvPriority' field is not needed, because the meta-variable
--   cannot be instantiated.
-- * The 'mvFrozen' field is not needed, because there is no point in
--   freezing instantiated meta-variables.
-- * The 'mvListeners' field is not needed, because no meta-variable
--   should be listening to this one.
-- * The 'mvTwin' field is not needed, because the meta-variable has
--   already been instantiated.
-- * The 'mvPermutation' is currently removed, but could be retained
--   if it turns out to be useful for something.
-- * The only part of the 'mvInfo' field that is kept is the
--   'miModality' field. The 'miMetaOccursCheck' and 'miGeneralizable'
--   fields are omitted, because the meta-variable has already been
--   instantiated. The 'Range' that is part of the 'miClosRange' field
--   and the 'miNameSuggestion' field are omitted because instantiated
--   meta-variables are typically not presented to users. Finally the
--   'Closure' part of the 'miClosRange' field is omitted because it
--   can be large (at least if we ignore potential sharing).

data RemoteMetaVariable = RemoteMetaVariable
  { rmvInstantiation :: Instantiation
  , rmvModality      :: Modality
  , rmvJudgement     :: Judgement MetaId
  }
  deriving (Show, Generic)

-- | Solving a 'CheckArgs' constraint may or may not check the target type. If
--   it did, it returns a handle to any unsolved constraints.
data CheckedTarget = CheckedTarget (Maybe ProblemId)
                   | NotCheckedTarget
  deriving Show

data PrincipalArgTypeMetas = PrincipalArgTypeMetas
  { patmMetas     :: Args -- ^ metas created for hidden and instance arguments
                          --   in the principal argument's type
  , patmRemainder :: Type -- ^ principal argument's type, stripped of hidden and
                          --   instance arguments
  }
  deriving Generic

instance AllMetas PrincipalArgTypeMetas where
  allMetas f (PrincipalArgTypeMetas vs ty) = allMetas f (vs,ty)

data TypeCheckingProblem
  = CheckExpr Comparison A.Expr Type
  | CheckArgs Comparison ExpandHidden A.Expr [NamedArg A.Expr] Type Type (ArgsCheckState CheckedTarget -> TCM Term)
  | CheckProjAppToKnownPrincipalArg Comparison A.Expr ProjOrigin AmbiguousQName A.Expr A.Args Type Int Term Type PrincipalArgTypeMetas
  | CheckLambda Comparison (Arg (List1 (WithHiding Name), Maybe Type)) A.Expr Type
    -- ^ @(λ (xs : t₀) → e) : t@
    --   This is not an instance of 'CheckExpr' as the domain type
    --   has already been checked.
    --   For example, when checking
    --     @(λ (x y : Fin _) → e) : (x : Fin n) → ?@
    --   we want to postpone @(λ (y : Fin n) → e) : ?@ where @Fin n@
    --   is a 'Type' rather than an 'A.Expr'.
  | DisambiguateConstructor ConstructorDisambiguationData (ConHead -> TCM Term)
    -- ^ A stuck constructor disambiguation with the bits to retry it on and the success continuation.
  | DoQuoteTerm Comparison Term Type -- ^ Quote the given term and check type against `Term`
  deriving Generic

-- | Information we have constructored in the middle of disambiguating a constructor.
data ConstructorDisambiguationData = ConstructorDisambiguationData
  -- bcd for blocked constructor disambiguation
  { bcdConName    :: QName
      -- ^ One of the eligible ambiguous names (for error messages).
  , bcdCandidates :: List1 (QName, Type, ConHead)
      -- ^ The possible candidates for disambiguation
  , bcdArguments  :: A.Args
      -- ^ The arguments given to the constructor.
  , bcdType       :: Type
      -- ^ The type of the constructor application
  } deriving Generic

instance Pretty MetaInstantiation where
  pretty = \case
    OpenMeta UnificationMeta                 -> "Open"
    OpenMeta InstanceMeta                    -> "OpenInstance"
    PostponedTypeCheckingProblem{}           -> "PostponedTypeCheckingProblem (...)"
    BlockedConst t                           -> hsep [ "BlockedConst", parens (pretty t) ]
    InstV Instantiation{ instTel, instBody } -> hsep [ "InstV", pretty instTel, parens (pretty instBody) ]

-- | Meta variable priority:
--   When we have an equation between meta-variables, which one
--   should be instantiated?
--
--   Higher value means higher priority to be instantiated.
newtype MetaPriority = MetaPriority Int
    deriving (Eq, Ord, Show, NFData)

data RunMetaOccursCheck
  = RunMetaOccursCheck
  | DontRunMetaOccursCheck
  deriving (Eq, Ord, Show, Generic)

-- | @MetaInfo@ is cloned from one meta to the next during pruning.
data MetaInfo = MetaInfo
  { miClosRange       :: Closure Range -- TODO: Not so nice. But we want both to have the environment of the meta (Closure) and its range.
  , miModality        :: Modality           -- ^ Instantiable with irrelevant/erased solution?
  , miMetaOccursCheck :: RunMetaOccursCheck -- ^ Run the extended occurs check that goes in definitions?
  , miNameSuggestion  :: MetaNameSuggestion
    -- ^ Used for printing.
    --   @Just x@ if meta-variable comes from omitted argument with name @x@.
  , miGeneralizable   :: Arg DoGeneralize
    -- ^ Should this meta be generalized if unsolved? If so, at what ArgInfo?
  }
  deriving Generic

instance LensModality MetaInfo where
  getModality = miModality
  setModality mod mi = mi { miModality = mod }
  mapModality f mi = mi { miModality = f $ miModality mi }

instance LensQuantity MetaInfo where
  getQuantity   = getQuantity . getModality
  mapQuantity f = mapModality (mapQuantity f)

instance LensRelevance MetaInfo where
  mapRelevance f = mapModality (mapRelevance f)

instance LensModalPolarity MetaInfo where
  getModalPolarity   = getModalPolarity . getModality
  mapModalPolarity f = mapModality (mapModalPolarity f)

-- | Append an 'ArgName' to a 'MetaNameSuggestion', for computing the
-- name suggestions of eta-expansion metas. If the 'MetaNameSuggestion'
-- is empty or an underscore, the field name is taken as the suggestion.
suffixNameSuggestion :: MetaNameSuggestion -> ArgName -> MetaNameSuggestion
suffixNameSuggestion "_"    field = field
suffixNameSuggestion ""     field = field
suffixNameSuggestion record field = record ++ "." ++ field

instance Pretty NamedMeta where
  pretty (NamedMeta "" x) = pretty x
  pretty (NamedMeta "_" x) = pretty x
  pretty (NamedMeta s  x) = text $ "_" ++ s ++ prettyShow x

-- | Used for meta-variables from the current module.

type LocalMetaStore = Map MetaId MetaVariable

{-# SPECIALIZE Map.insert :: MetaId -> v -> Map MetaId v -> Map MetaId v #-}
{-# SPECIALIZE Map.lookup :: MetaId -> Map MetaId v -> Maybe v #-}

-- | Used for meta-variables from other modules (and in 'Interface's).

type RemoteMetaStore = HashMap MetaId RemoteMetaVariable

instance HasRange MetaInfo where
  getRange = clValue . miClosRange

instance HasRange MetaVariable where
    getRange m = getRange $ getMetaInfo m

instance SetRange MetaInfo where
  setRange r m = m { miClosRange = (miClosRange m) { clValue = r }}

instance SetRange MetaVariable where
  setRange r m = m { mvInfo = setRange r (mvInfo m) }

instance LensModality MetaVariable where
  getModality = getModality . mvInfo
  setModality mod mv = mv { mvInfo = setModality mod $ mvInfo mv }
  mapModality f mv = mv { mvInfo = mapModality f $ mvInfo mv }

instance LensRelevance MetaVariable where
  setRelevance mod mv = mv { mvInfo = setRelevance mod $ mvInfo mv }

instance LensQuantity MetaVariable where
  getQuantity   = getQuantity . getModality
  mapQuantity f = mapModality (mapQuantity f)

instance LensModality RemoteMetaVariable where
  getModality      = rmvModality
  mapModality f mv = mv { rmvModality = f $ rmvModality mv }

instance LensRelevance RemoteMetaVariable where
  mapRelevance f = mapModality (mapRelevance f)

instance LensQuantity RemoteMetaVariable where
  mapQuantity f = mapModality (mapQuantity f)

instance LensModalPolarity RemoteMetaVariable where
  mapModalPolarity f = mapModality (mapModalPolarity f)

normalMetaPriority :: MetaPriority
normalMetaPriority = MetaPriority 0

lowMetaPriority :: MetaPriority
lowMetaPriority = MetaPriority (-10)

highMetaPriority :: MetaPriority
highMetaPriority = MetaPriority 10

getMetaInfo :: MetaVariable -> Closure Range
getMetaInfo = miClosRange . mvInfo

getMetaScope :: MetaVariable -> ScopeInfo
getMetaScope m = clScope $ getMetaInfo m

getMetaEnv :: MetaVariable -> TCEnv
getMetaEnv m = clEnv $ getMetaInfo m

getMetaSig :: MetaVariable -> Signature
getMetaSig m = clSignature $ getMetaInfo m

-- Lenses

metaFrozen :: Lens' MetaVariable Frozen
metaFrozen f mv = f (mvFrozen mv) <&> \ x -> mv { mvFrozen = x }

_mvInfo :: Lens' MetaVariable MetaInfo
_mvInfo f mv = (f $! mvInfo mv) <&> \ mi -> mv { mvInfo = mi }

-- Lenses onto Closure Range

instance LensClosure MetaInfo Range where
  lensClosure f mi = (f $! miClosRange mi) <&> \ cl -> mi { miClosRange = cl }

instance LensClosure MetaVariable Range where
  lensClosure = _mvInfo . lensClosure

-- Lenses onto IsAbstract

instance LensIsAbstract TCEnv where
  lensIsAbstract f env =
     -- Andreas, 2019-08-19
     -- Using $! to prevent space leaks like #1829.
     -- This can crash when trying to get IsAbstract from IgnoreAbstractMode.
    (f $! fromMaybe __IMPOSSIBLE__ (aModeToDef $ env ^. eAbstractMode))
    <&> \a -> env & eAbstractMode .~ aDefToMode a

instance LensIsAbstract (Closure a) where
  lensIsAbstract = lensTCEnv . lensIsAbstract

instance LensIsAbstract MetaInfo where
  lensIsAbstract = lensClosure . lensIsAbstract

instance LensIsAbstract MetaVariable where
  lensIsAbstract = _mvInfo . lensIsAbstract

instance LensIsOpaque TCEnv where
  lensIsOpaque f env =
    (f $! case env ^. eCurrentOpaqueId of { Just x -> OpaqueDef x ; Nothing -> TransparentDef })
    <&> \case OpaqueDef x    -> env & eCurrentOpaqueId .~ Just x
              TransparentDef -> env & eCurrentOpaqueId .~ Nothing

----------------------------------------------------------------------------------------------------
-- ** Interaction meta variables
----------------------------------------------------------------------------------------------------

-- | Interaction points are created by the scope checker who sets the range.
--   The meta variable is created by the type checker and then hooked up to the
--   interaction point.
data InteractionPoint = InteractionPoint
  { ipRange    :: Range        -- ^ The position of the interaction point.
  , ipMeta     :: Maybe MetaId -- ^ The meta variable, if any, holding the type etc.
  , ipSolved   :: Bool         -- ^ Has this interaction point already been solved?
  , ipClause   :: IPClause
    -- ^ The clause of the interaction point (if any).
    --   Used for case splitting.
  , ipBoundary :: IPBoundary
  }
  deriving Generic

instance Eq InteractionPoint where (==) = (==) `on` ipMeta

instance HasTag InteractionPoint where
  type Tag InteractionPoint = MetaId
  tag = ipMeta

-- | Data structure managing the interaction points.
--
--   We never remove interaction points from this map, only set their
--   'ipSolved' to @True@.  (Issue #2368)
type InteractionPoints = BiMap InteractionId InteractionPoint

-- | Flag to indicate whether the meta is overapplied in the
--   constraint.  A meta is overapplied if it has more arguments than
--   the size of the telescope in its creation environment
--   (as stored in MetaInfo).
data Overapplied = Overapplied | NotOverapplied
  deriving (Eq, Show, Generic)

newtype IPBoundary' t = IPBoundary
  { getBoundary :: Map (IntMap Bool) t
  }
  deriving (Show, Functor, Foldable, Traversable, Generic)

type IPBoundary = IPBoundary' Term

-- | Which clause is an interaction point located in?
data IPClause = IPClause
  { ipcQName    :: QName              -- ^ The name of the function.
  , ipcClauseNo :: ClauseNumber       -- ^ The number of the clause of this function.
  , ipcType     :: Type               -- ^ The type of the function
  , ipcWithSub  :: IsWithFunction Substitution -- ^ Module parameter substitution
  , ipcClause   :: A.SpineClause      -- ^ The original AST clause.
  , ipcClosure  :: Closure ()         -- ^ Environment for rechecking the clause.
  }
  | IPNoClause -- ^ The interaction point is not in the rhs of a clause.
  deriving (Generic)

instance Eq IPClause where
  IPNoClause           == IPNoClause             = True
  IPClause x i _ _ _ _ == IPClause x' i' _ _ _ _ = x == x' && i == i'
  _                    == _                      = False

----------------------------------------------------------------------------------------------------
-- ** Signature
----------------------------------------------------------------------------------------------------

data Signature = Sig
      { _sigSections     :: Sections
      , _sigDefinitions  :: Definitions
      , _sigRewriteRules :: GlobalRewriteRuleMap
        -- ^ The rewrite rules defined in this file.
      , _sigInstances    :: InstanceTable
      }
  deriving (Show, Generic)

instance Null Signature where
  empty = Sig empty empty empty empty
  null (Sig a b c d) = null a && null b && null c && null d

sigSections :: Lens' Signature Sections
sigSections f s =
  f (_sigSections s) <&>
  \x -> s {_sigSections = x}

sigDefinitions :: Lens' Signature Definitions
sigDefinitions f s =
  f (_sigDefinitions s) <&>
  \x -> s {_sigDefinitions = x}

sigInstances :: Lens' Signature InstanceTable
sigInstances f s = f (_sigInstances s) <&> \x -> s {_sigInstances = x}

sigRewriteRules :: Lens' Signature GlobalRewriteRuleMap
sigRewriteRules f s =
  f (_sigRewriteRules s) <&>
  \x -> s {_sigRewriteRules = x}

type Sections    = Map ModuleName Section
type Definitions = HashMap QName Definition
type GlobalRewriteRuleMap = HashMap QName GlobalRewriteRules
type DisplayForms = HashMap QName (List1 LocalDisplayForm)

{-# SPECIALIZE HMap.insert :: QName -> v -> HashMap QName v -> HashMap QName v #-}
{-# SPECIALIZE HMap.lookup :: QName -> HashMap QName v -> Maybe v #-}

newtype Section = Section { _secTelescope :: Telescope }
  deriving (Show, NFData)

instance Pretty Section where
  pretty = pretty . _secTelescope

secTelescope :: Lens' Section Telescope
secTelescope f s =
  f (_secTelescope s) <&>
  \x -> s {_secTelescope = x}

emptySignature :: Signature
emptySignature = Sig Map.empty HMap.empty HMap.empty mempty

-- | A @DisplayForm@ is in essence a rewrite rule @q ts --> dt@ for a defined symbol (could be a
--   constructor as well) @q@. The right hand side is a 'DisplayTerm' which is used to 'reify' to a
--   more readable 'Abstract.Syntax'.
--
--   The patterns @ts@ are just terms, but the first @dfPatternVars@ variables are pattern variables
--   that matches any term.
data DisplayForm = Display
  { dfPatternVars :: Nat
    -- ^ Number @n@ of pattern variables in 'dfPats'.
  , dfPats :: Elims
    -- ^ Left hand side patterns, the @n@ first free variables are pattern variables,
    --   any variables above @n@ are fixed and only match that particular variable. This
    --   happens when you have display forms inside parameterised modules that match on the module
    --   parameters. The 'ArgInfo' is ignored in these patterns.
  , dfRHS :: DisplayTerm
    -- ^ Right hand side.
  }
  deriving (Show, Generic)

type LocalDisplayForm = Open DisplayForm

-- | A structured presentation of a 'Term' for reification into
--   'Abstract.Syntax'.
data DisplayTerm
  = DWithApp DisplayTerm (List1 DisplayTerm) Elims
    -- ^ @(f vs | ws) es@.
    --   The first 'DisplayTerm' is the parent function @f@ with its args @vs@.
    --   The list of 'DisplayTerm's are the with expressions @ws@.
    --   The 'Elims' are additional arguments @es@
    --   (possible in case the with-application is of function type)
    --   or projections (if it is of record type).
  | DCon ConHead ConInfo [Arg DisplayTerm]
    -- ^ @c vs@.
  | DDef QName [Elim' DisplayTerm]
    -- ^ @d vs@.
  | DDot' Term Elims
    -- ^ @.(v es)@.  See 'DTerm''.
  | DTerm' Term Elims
    -- ^ @v es@.
    --   This is a frozen elimination that is not always safe to run,
    --   because display forms may be ill-typed.
    --   (See issue #6476.)
  deriving (Show, Generic)

pattern DDot :: Term -> DisplayTerm
pattern DDot v = DDot' v []

pattern DTerm :: Term -> DisplayTerm
pattern DTerm v = DTerm' v []

instance Pretty DisplayTerm where
  prettyPrec p v =
    case v of
      DTerm v           -> prettyPrec p v
      DTerm' v es       -> prettyPrec 9 v `pApp` es
      DDot v            -> "." <> prettyPrec 10 v
      DDot' v es        -> "." <> parens (prettyPrec 9 v `pAp` es)
      DDef f es        -> pretty f `pApp` es
      DCon c _ vs      -> pretty (conName c) `pApp` map Apply vs
      DWithApp h ws es ->
        mparens (p > 0)
          (sep [ pretty h
               , nest 2 $ fsep $ fmap (\ w -> "|" <+> pretty w) ws
               ])
        `pApp` es
    where
      pApp :: Pretty el => Doc -> [el] -> Doc
      pApp d els = mparens (not (null els) && p > 9) $ pAp d els
      pAp :: Pretty el => Doc -> [el] -> Doc
      pAp d els = sep [d, nest 2 $ fsep (map (prettyPrec 10) els)]

instance Pretty DisplayForm where
  prettyPrec p (Display fv lhs rhs) = mparens (p > 9) $
    "Display" <?> fsep [ pshow fv, prettyPrec 10 lhs, prettyPrec 10 rhs ]

-- | By default, we have no display form.
defaultDisplayForm :: QName -> [LocalDisplayForm]
defaultDisplayForm c = []

instance TermLike NLPat where
  traverseTermM f = \case
    p@PVar{}       -> return p
    PDef d ps      -> PDef d <$> traverseTermM f ps
    PLam i p       -> PLam i <$> traverseTermM f p
    PPi a b        -> PPi <$> traverseTermM f a <*> traverseTermM f b
    PSort s        -> PSort <$> traverseTermM f s
    PBoundVar i ps -> PBoundVar i <$> traverseTermM f ps
    PTerm t        -> PTerm <$> f t

  foldTerm f t = case t of
    PVar{}         -> mempty
    PDef d ps      -> foldTerm f ps
    PLam i p       -> foldTerm f p
    PPi a b        -> foldTerm f (a, b)
    PSort s        -> foldTerm f s
    PBoundVar i ps -> foldTerm f ps
    PTerm t        -> foldTerm f t

instance AllMetas NLPat

instance TermLike NLPType where
  traverseTermM f (NLPType s t) = NLPType <$> traverseTermM f s <*> traverseTermM f t

  foldTerm f (NLPType s t) = foldTerm f (s, t)

instance AllMetas NLPType

instance TermLike NLPSort where
  traverseTermM f = \case
    PUniv u p         -> PUniv u <$> traverseTermM f p
    s@PInf{}          -> return s
    s@PSizeUniv{}     -> return s
    s@PLockUniv{}     -> return s
    s@PLevelUniv{}    -> return s
    s@PIntervalUniv{} -> return s

  foldTerm f t = case t of
    PUniv _ p         -> foldTerm f p
    s@PInf{}          -> mempty
    s@PSizeUniv{}     -> mempty
    s@PLockUniv{}     -> mempty
    s@PLevelUniv{}    -> mempty
    s@PIntervalUniv{} -> mempty

instance AllMetas NLPSort

type GlobalRewriteRules = [GlobalRewriteRule]

-- | Rewrite rules can be added independently from function clauses.
data GlobalRewriteRule = GlobalRewriteRule
  { grName    :: QName      -- ^ Name of rewrite rule @q : Γ → f ps ≡ rhs@
                            --   where @≡@ is the rewrite relation.
  , grContext :: Telescope  -- ^ @Γ@.
  , grHead    :: QName      -- ^ @f@.
  , grPats    :: PElims     -- ^ @Γ ⊢ f ps : t@.
  , grRHS     :: Term       -- ^ @Γ ⊢ rhs : t@.
  , grType    :: Type       -- ^ @Γ ⊢ t@.
  , grFromClause :: Bool    -- ^ Was this rewrite rule created from a clause in
                            --   the definition of the function?
  , grTopModule  :: TopLevelModuleName
      -- ^ In which file is this rewrite rule defined?
      --   This information is used to eliminate rewrite rules that happen to be
      --   in 'stImports' but are not actually transitively imported.

      --   See issue #4343 (Andreas, 2025-06-05).
  }
    deriving (Show, Generic)

grHasProjectionPattern :: GlobalRewriteRule -> Bool
grHasProjectionPattern rew = any (isJust . isProjElim) $ grPats rew

type RewriteRules = [RewriteRule]

-- | Map from head symbols to local rewrite rules
--   While the head symbols need to be eagerly updated to live in the current
--   context, the rewrite rules do not. They instead each store a checkpoint id.
data LocalRewriteRuleMap = LocalRewriteRuleMap
  { defHeadedRews :: HashMap QName [Open RewriteRule]
  , varHeadedRews :: IntMap [Open RewriteRule]
  }
    deriving (Show, Generic)

{-# INLINE lrewsDefHeaded #-}
lrewsDefHeaded :: Lens' LocalRewriteRuleMap (HashMap QName [Open RewriteRule])
lrewsDefHeaded = \f rs -> f (defHeadedRews rs) <&> \ rs' -> rs { defHeadedRews = rs' }

{-# INLINE lrewsVarHeaded #-}
lrewsVarHeaded :: Lens' LocalRewriteRuleMap (IntMap [Open RewriteRule])
lrewsVarHeaded = \f rs -> f (varHeadedRews rs) <&> \ rs' -> rs { varHeadedRews = rs' }

instance Null LocalRewriteRuleMap where
  empty                               = LocalRewriteRuleMap empty empty
  null  (LocalRewriteRuleMap rs1 rs2) = null rs1 && null rs2

-- | Information about an @instance@ definition.
data InstanceInfo = InstanceInfo
  { instanceClass   :: QName       -- ^ Name of the "class" this is an instance for
  , instanceOverlap :: OverlapMode -- ^ Does this instance have a specified overlap mode?
  }
    deriving (Show, Generic)

data Definition = Defn
  { defArgInfo        :: ArgInfo -- ^ Hiding should not be used.
  , defName           :: QName   -- ^ The canonical name, used e.g. in compilation.
  , defType           :: Type    -- ^ Type of the lifted definition.
  , defPolarity       :: [Polarity]
    -- ^ Variance information on arguments of the definition.
    --   Does not include info for dropped parameters to
    --   projection(-like) functions and constructors.
  , defArgOccurrences :: [Occurrence]
    -- ^ Positivity information on arguments of the definition.
    --   Does not include info for dropped parameters to
    --   projection(-like) functions and constructors.

    --   Sometimes Agda looks up 'Occurrence's in these lists based on
    --   their position, so one might consider replacing the list
    --   with, say, an 'IntMap'. However, presumably these lists tend
    --   to be short, in which case 'IntMap's could be slower than
    --   lists. For instance, at one point the longest list
    --   encountered for the standard library (in serialised
    --   interfaces) had length 27. Distribution:
    --
    --   Length, number of lists
    --   -----------------------
    --
    --    0, 2444
    --    1,  721
    --    2,  433
    --    3,  668
    --    4,  602
    --    5,  624
    --    6,  626
    --    7,  484
    --    8,  375
    --    9,  264
    --   10,  305
    --   11,  188
    --   12,  171
    --   13,  108
    --   14,   84
    --   15,   80
    --   16,   38
    --   17,   23
    --   18,   16
    --   19,    8
    --   20,    7
    --   21,    5
    --   22,    2
    --   23,    3
    --   27,    1
  , defGeneralizedParams :: [Maybe Name]
    -- ^ Gives the name of the (bound variable) parameter for named generalized
    --   parameters. This is needed to bring it into scope when type checking
    --   the data/record definition corresponding to a type with generalized
    --   parameters.
  , defDisplay        :: [LocalDisplayForm]
  , defMutual         :: MutualId
  , defCompiledRep    :: CompiledRepresentation
  , defInstance       :: Maybe InstanceInfo
    -- ^ @Just q@ when this definition is an instance.
  , defCopy           :: Bool
    -- ^ Has this function been created by a module instantiation?
  , defMatchable      :: Set QName
    -- ^ The set of symbols with rewrite rules that match against this symbol
    -- Does not account for local rewrite rules
  , defNoCompilation  :: Bool
    -- ^ should compilers skip this? Used for e.g. cubical's comp
  , defInjective      :: Bool
    -- ^ Should the def be treated as injective by the pattern matching unifier?
  , defCopatternLHS'   :: Bool
    -- ^ Is this a function defined by copatterns?
    -- Does not account for local rewrite rules
  , defBlocked        :: Blocked_
    -- ^ What blocking tag to use when we cannot reduce this def?
    --   Used when checking a function definition is blocked on a meta
    --   in the type.
  , defLanguage       :: !Language
    -- ^ The language used for the definition.
  , defMightContainMetas :: !Bool
    -- ^ If this is 'False', the definition doesn't contain metavariables. If 'True', the definition
    -- may or may not contain metavariables. This field is updated by 'TypeChecking.DeadCode', and
    -- it's used to avoid unnecessary 'instantiateFull' on the definition before serialization.
  , theDef               :: Defn
  }
    deriving (Show, Generic)

instance LensArgInfo Definition where
  getArgInfo = defArgInfo
  mapArgInfo f def = def { defArgInfo = f $ defArgInfo def }

instance LensModality  Definition where
instance LensQuantity  Definition where
instance LensRelevance Definition where
instance LensModalPolarity Definition where

data NumGeneralizableArgs
  = NoGeneralizableArgs
  | SomeGeneralizableArgs !Int
    -- ^ When lambda-lifting new args are generalizable if
    --   'SomeGeneralizableArgs', also when the number is zero.
  deriving Show

lensTheDef :: Lens' Definition Defn
lensTheDef f d = f (theDef d) <&> \ df -> d { theDef = df }

-- | Create a definition with sensible defaults.
defaultDefn ::
  ArgInfo -> QName -> Type -> Language -> Defn -> Definition
defaultDefn info x t lang def = Defn
  { defArgInfo           = info
  , defName              = x
  , defType              = t
  , defPolarity          = []
  , defArgOccurrences    = []
  , defGeneralizedParams = []
  , defDisplay           = defaultDisplayForm x
  , defMutual            = 0
  , defCompiledRep       = noCompiledRep
  , defInstance          = Nothing
  , defCopy              = False
  , defMatchable         = Set.empty
  , defNoCompilation     = False
  , defInjective         = False
  , defCopatternLHS'     = False
  , defBlocked           = NotBlocked ReallyNotBlocked ()
  , defLanguage          = lang
  , defMightContainMetas = True
  , theDef               = def
  }

instance Pretty Polarity where
  pretty = text . \case
    Covariant     -> "+"
    Contravariant -> "-"
    Invariant     -> "*"
    Nonvariant    -> "_"

-- | Information about whether an argument is forced by the type of a function.
data IsForced
  = Forced
  | NotForced
  deriving (Show, Eq, Generic)

-- | The backends are responsible for parsing their own pragmas.
data CompilerPragma = CompilerPragma Range String
  deriving (Show, Eq, Generic)

instance HasRange CompilerPragma where
  getRange (CompilerPragma r _) = r

jsBackendName, ghcBackendName :: BackendName
jsBackendName  = "JS"
ghcBackendName = "GHC"

type CompiledRepresentation = Map BackendName [CompilerPragma]

noCompiledRep :: CompiledRepresentation
noCompiledRep = Map.empty

-- A face represented as a list of equality constraints.
-- (r,False) ↦ (r = i0)
-- (r,True ) ↦ (r = i1)
type Face = [(Term,Bool)]

-- | An alternative representation of partial elements in a telescope:
--   Γ ⊢ λ Δ. [φ₁ u₁, ... , φₙ uₙ] : Δ → PartialP (∨_ᵢ φᵢ) T
--   see cubicaltt paper (however we do not store the type T).
data System = System
  { systemTel :: Telescope
    -- ^ the telescope Δ, binding vars for the clauses, Γ ⊢ Δ
  , systemClauses :: [(Face,Term)]
    -- ^ a system [φ₁ u₁, ... , φₙ uₙ] where Γ, Δ ⊢ φᵢ and Γ, Δ, φᵢ ⊢ uᵢ
  } deriving (Show, Generic)

-- | Additional information for extended lambdas.
data ExtLamInfo = ExtLamInfo
  { extLamModule    :: ModuleName
    -- ^ For complicated reasons the scope checker decides the QName of a
    --   pattern lambda, and thus its module. We really need to decide the
    --   module during type checking though, since if the lambda appears in a
    --   refined context the module picked by the scope checker has very much
    --   the wrong parameters.
  , extLamAbsurd :: Bool
    -- ^ Was this definition created from an absurd lambda @λ ()@?
  , extLamSys :: !(Strict.Maybe System)
  } deriving (Show, Generic)

modifySystem :: (System -> System) -> ExtLamInfo -> ExtLamInfo
modifySystem f e = let !e' = e { extLamSys = f <$> extLamSys e } in e'

-- | Additional information for projection 'Function's.
data Projection = Projection
  { projProper    :: Maybe QName
    -- ^ @Nothing@ if only projection-like, @Just r@ if record projection.
    --   The @r@ is the name of the record type projected from.
    --   This field is updated by module application.
  , projOrig      :: QName
    -- ^ The original projection name
    --   (current name could be from module application).
  , projFromType  :: Arg QName
    -- ^ Type projected from. Original record type if @projProper = Just{}@.
    --   Also stores @ArgInfo@ of the principal argument.
    --   This field is unchanged by module application.
  , projIndex     :: Int
    -- ^ Index of the record argument.
    --   Start counting with 1, because 0 means that
    --   it is already applied to the record value.
    --   This can happen in module instantiation, but
    --   then either the record value is @var 0@, or @funProjection == Left _@.
  , projLams :: ProjLams
    -- ^ Term @t@ to be be applied to record parameters and record value.
    --   The parameters will be dropped.
    --   In case of a proper projection, a postfix projection application
    --   will be created: @t = \ pars r -> r .p@
    --   (Invariant: the number of abstractions equals 'projIndex'.)
    --   In case of a projection-like function, just the function symbol
    --   is returned as 'Def':  @t = \ pars -> f@.
  } deriving (Show, Generic)

-- | Abstractions to build projection function (dropping parameters).
newtype ProjLams = ProjLams { getProjLams :: [Arg ArgName] }
  deriving (Show, Null, Generic)

-- | Building the projection function (which drops the parameters).
projDropPars :: Projection -> ProjOrigin -> Term
-- Proper projections:
projDropPars (Projection Just{} d _ _ lams) o =
  case initLast $ getProjLams lams of
    Nothing -> Def d []
    Just (pars, Arg i y) ->
      let core = FLam i $ Abs y $ Var 0 [Proj o d] in
      List.foldr (\ (Arg ai x) -> FLam ai . NoAbs x) core pars
-- Projection-like functions:
projDropPars (Projection Nothing d _ _ lams) o =
  List.foldr (\ (Arg ai x) -> FLam ai . NoAbs x) (Def d []) $
    initWithDefault __IMPOSSIBLE__ $ getProjLams lams

-- | The info of the principal (record) argument.
projArgInfo :: Projection -> ArgInfo
projArgInfo (Projection _ _ _ _ lams) =
  maybe __IMPOSSIBLE__ getArgInfo $ lastMaybe $ getProjLams lams

-- | Provenance of the eta equality.
-- Keep constructors in order @'EtaFromOption' < 'EtaFromDirective' < 'EtaFromPragma'@.
data EtaProvenance
  = EtaFromOption      -- ^ Default stemming from option ('etaEnabled') and inductivity.
  | EtaFromDirective   -- ^ User specified @(no-)eta-equality@ in record directive.
  | EtaFromPragma      -- ^ User specified eta-equality through pragma, overruling safety checks.
  deriving (Eq, Ord, Show, Generic, Enum, Bounded)

-- | Should a record type admit eta-equality?
data EtaEquality = EtaEquality
  { theEtaEquality :: !HasEta          -- ^ Eta or no eta?
  , etaProvenance  :: !EtaProvenance   -- ^ Where does this information come from?
  }
  deriving (Show, Eq, Generic)

instance PatternMatchingAllowed EtaEquality where
  patternMatchingAllowed = patternMatchingAllowed . theEtaEquality

instance CopatternMatchingAllowed EtaEquality where
  copatternMatchingAllowed = copatternMatchingAllowed . theEtaEquality

-- | Make sure we do not overwrite a user specification.
setEtaEquality ::
     EtaEquality   -- ^ New value.  Must have higher provenance than old value.
  -> EtaEquality   -- ^ Old value.
  -> EtaEquality   -- ^ New value, or crash if invariant is violated.
setEtaEquality eta@(EtaEquality _ newProvenance) (EtaEquality _ oldProvenance)
  | newProvenance > oldProvenance = eta
  | otherwise = __IMPOSSIBLE__

data FunctionFlag
  = FunStatic  -- ^ Should calls to this function be normalised at compile-time?
  | FunInline  -- ^ Should calls to this function be inlined by the compiler?
  | FunMacro   -- ^ Is this function a macro?
  | FunFirstOrder
      -- ^ Is this function @INJECTIVE_FOR_INFERENCE@?
      -- Indicates whether the first-order shortcut should be applied to the definition.
  | FunErasure
      -- ^ Was @--erasure@ in effect when the function was defined?
      -- (This can affect the type of a projection.)
  | FunAbstract
      -- ^ Is the function abstract?
  | FunProj
      -- ^ Is this function a descendant of a field (typically, a projection)?
  deriving (Eq, Ord, Enum, Show, Generic, Ix, Bounded)

instance SmallSetElement FunctionFlag
instance KillRange (SmallSet FunctionFlag) where killRange = id

data CompKit = CompKit
  { nameOfHComp :: Maybe QName
  , nameOfTransp :: Maybe QName
  }
  deriving (Eq, Ord, Show, Generic)

emptyCompKit :: CompKit
emptyCompKit = CompKit Nothing Nothing

-- | Is a constructor of a data type a path constructor (HIT constructor)
--   or an ordinary "point" constructor?
data IsPathCons = PathCons | PointCons
  deriving (Eq, Show, Generic)

defaultAxiom :: Defn
defaultAxiom = Axiom False

constTranspAxiom :: Defn
constTranspAxiom = Axiom True

data Defn
  = AxiomDefn AxiomData
      -- ^ Postulate.
  | DataOrRecSigDefn DataOrRecSigData
      -- ^ Data or record type signature that doesn't yet have a definition.
  | GeneralizableVar
      -- ^ Generalizable variable (introduced in @variable@ block).
      NumGeneralizableArgs
        -- ^ For a generalized variable, shows how many arguments should be generalised.
  | AbstractDefn Defn
      -- ^ Returned by 'getConstInfo' if definition is abstract.
  | FunctionDefn FunctionData
  | DatatypeDefn DatatypeData
  | RecordDefn RecordData
  | ConstructorDefn ConstructorData
  | PrimitiveDefn PrimitiveData
      -- ^ Primitive or builtin functions.
  | PrimitiveSortDefn PrimitiveSortData
    deriving (Show, Generic)

{-# COMPLETE
  Axiom, DataOrRecSig, GeneralizableVar, AbstractDefn,
  Function, Datatype, Record, Constructor, Primitive, PrimitiveSort #-}

data AxiomData = AxiomData
  { _axiomConstTransp :: Bool
    -- ^ Can transp for this postulate be constant?
    --   Set to @True@ for builtins like String.
  } deriving (Show, Generic)

pattern Axiom :: Bool -> Defn
pattern Axiom{ axiomConstTransp } = AxiomDefn (AxiomData axiomConstTransp)

data DataOrRecSigData = DataOrRecSigData
  { _datarecPars :: !Int
       -- ^ Number of parameters.
  , _datarecKind :: !DataOrRecord_
       -- ^ Is it a @data@ or @record@ signature?
  } deriving (Show, Generic)

pattern DataOrRecSig :: Int -> DataOrRecord_ -> Defn
pattern DataOrRecSig{ datarecPars, datarecKind } = DataOrRecSigDefn (DataOrRecSigData datarecPars datarecKind)

-- | Indicates the reason behind a function having not been marked
-- projection-like.
data ProjectionLikenessMissing
  = MaybeProjection
    -- ^ Projection-likeness analysis has not run on this function yet.
    -- It may do so in the future.
  | NeverProjection
    -- ^ The user has requested that this function be not be marked
    -- projection-like. The analysis may already have run on this
    -- function, but the results have been discarded, and it will not be
    -- run again.
  deriving (Show, Generic, Enum, Bounded)

data FunctionData = FunctionData
  { _funClauses        :: [Clause]
  , _funCompiled       :: Maybe CompiledClauses
      -- ^ 'Nothing' while function is still type-checked.
      --   @Just cc@ after type and coverage checking and
      --   translation to case trees.
  , _funSplitTree      :: Maybe SplitTree
      -- ^ The split tree constructed by the coverage
      --   checker. Needed to re-compile the clauses after
      --   forcing translation.
  , _funTreeless       :: Maybe Compiled
      -- ^ Intermediate representation for compiler backends.
  , _funCovering       :: [Clause]
      -- ^ Covering clauses computed by coverage checking.
      --   Erased by (IApply) confluence checking(?)
  , _funInv            :: FunctionInverse
  , _funMutual         :: Maybe [QName]
      -- ^ Mutually recursive functions, @data@s and @record@s.
      --   Does include this function.
      --   Empty list if not recursive.
      --   @Nothing@ if not yet computed (by positivity checker).
  , _funProjection     :: Either ProjectionLikenessMissing Projection
      -- ^ Is it a record projection?
      --   If yes, then return the name of the record type and index of
      --   the record argument.  Start counting with 1, because 0 means that
      --   it is already applied to the record. (Can happen in module
      --   instantiation.) This information is used in the termination
      --   checker.
  , _funFlags          :: SmallSet FunctionFlag
      -- ^ Various boolean flags pertaining to the function definition, see 'FunctionFlag'.
  , _funTerminates     :: Maybe Bool
      -- ^ Has this function been termination checked?  Did it pass?
  , _funExtLam         :: Maybe ExtLamInfo
      -- ^ Is this function generated from an extended lambda?
      --   If yes, then return the number of hidden and non-hidden lambda-lifted arguments.
  , _funWith           :: IsWithFunction QName
      -- ^ Is this a generated with-function?
      --   If yes, then what's the name of the parent function?
  , _funIsKanOp        :: Maybe QName
      -- ^ Is this a helper for one of the Kan operations (transp,
      -- hcomp) on data types/records? If so, for which data type?
  , _funOpaque         :: IsOpaque
      -- ^ Is this function opaque? If so, and we're not in an opaque
      -- block that includes this function('s name), it will be treated
      -- abstractly.
  } deriving (Show, Generic)

pattern Function
  :: [Clause]
  -> Maybe CompiledClauses
  -> Maybe SplitTree
  -> Maybe Compiled
  -> [Clause]
  -> FunctionInverse
  -> Maybe [QName]
  -> Either ProjectionLikenessMissing Projection
  -> SmallSet FunctionFlag
  -> Maybe Bool
  -> Maybe ExtLamInfo
  -> IsWithFunction QName
  -> Maybe QName
  -> IsOpaque
  -> Defn
pattern Function
  { funClauses
  , funCompiled
  , funSplitTree
  , funTreeless
  , funCovering
  , funInv
  , funMutual
  , funProjection
  , funFlags
  , funTerminates
  , funExtLam
  , funWith
  , funIsKanOp
  , funOpaque
  } = FunctionDefn (FunctionData
    funClauses
    funCompiled
    funSplitTree
    funTreeless
    funCovering
    funInv
    funMutual
    funProjection
    funFlags
    funTerminates
    funExtLam
    funWith
    funIsKanOp
    funOpaque
  )

data DatatypeData = DatatypeData
  { _dataPars           :: Nat
      -- ^ Number of parameters.
  , _dataIxs            :: Nat
      -- ^ Number of indices.
  , _dataClause         :: Maybe Term
      -- ^ Was this data type created by a module application (is it a /copy/)?
      --   If yes, this is its definition, linking back to the original data type:
      --   a term @t@ such that @D args@ equals @t \`applyE\` args@.
      --   It is kept eta-contracted, so that it also unfolds
      --   underapplied occurrences of @D@ (issue #8545).
  , _dataCons           :: [QName]
      -- ^ Constructor names, ordered according to the order of their definition.
  , _dataSort           :: Sort
  , _dataMutual         :: Maybe [QName]
      -- ^ Mutually recursive functions, @data@s and @record@s.
      --   Does include this data type.
      --   Empty if not recursive.
      --   @Nothing@ if not yet computed (by positivity checker).
  , _dataPositivityCheck:: PositivityCheck
      -- ^ Should positivity errors be reported for this data type?
  , _dataAbstr          :: IsAbstract
  , _dataHIT            :: !IsHIT
      -- ^ Does this data type have any path constructors,
      --   i.e., is it a higher inductive type (HIT)?
  , _dataTranspIx       :: Maybe QName
      -- ^ If indexed datatype, name of the "index transport" function.
  , _dataTransp         :: Maybe QName
      -- ^ Transport function, should be available for all datatypes in supported sorts.
  } deriving (Show, Generic)

pattern Datatype
  :: Nat
  -> Nat
  -> (Maybe Term)
  -> [QName]
  -> Sort
  -> Maybe [QName]
  -> PositivityCheck
  -> IsAbstract
  -> IsHIT
  -> Maybe QName
  -> Maybe QName
  -> Defn

pattern Datatype
  { dataPars
  , dataIxs
  , dataClause
  , dataCons
  , dataSort
  , dataMutual
  , dataPositivityCheck
  , dataAbstr
  , dataHIT
  , dataTranspIx
  , dataTransp
  } = DatatypeDefn (DatatypeData
    dataPars
    dataIxs
    dataClause
    dataCons
    dataSort
    dataMutual
    dataPositivityCheck
    dataAbstr
    dataHIT
    dataTranspIx
    dataTransp
  )

data RecordData = RecordData
  { _recPars           :: Nat
      -- ^ Number of parameters.
  , _recClause         :: Maybe Term
      -- ^ Was this record type created by a module application (is it a /copy/)?
      --   If yes, this is its definition, linking back to the original record type.
      --   See '_dataClause'.
  , _recConHead        :: ConHead
      -- ^ Constructor name and fields.
  , _recNamedCon       :: Bool
      -- ^ Does this record have a @constructor@?
  , _recFields         :: [Dom QName]
      -- ^ The record field names.
  , _recTel            :: Telescope
      -- ^ The record field telescope. (Includes record parameters.)
      --   Note: @TelV recTel _ == telView' recConType@.
      --   Thus, @recTel@ is redundant.
  , _recMutual         :: Maybe [QName]
      -- ^ Mutually recursive functions, @data@s and @record@s.
      --   Does include this record.
      --   Empty if not recursive.
      --   @Nothing@ if not yet computed (by positivity checker).
  , _recPositivityCheck :: PositivityCheck
      -- ^ Should positivity errors be reported for this record type?
  , _recEtaEquality'    :: EtaEquality
      -- ^ Eta-expand at this record type?
      --   @False@ for unguarded recursive records and coinductive records
      --   unless the user specifies otherwise.
  , _recPatternMatching :: PatternOrCopattern
      -- ^ In case eta-equality is off, do we allow pattern matching on the
      --   constructor or construction by copattern matching?
      --   Having both loses subject reduction, see issue #4560.
      --   After positivity checking, this field is obsolete, part of 'EtaEquality'.
  , _recInduction      :: Maybe Induction
      -- ^ 'Inductive' or 'CoInductive'?  Matters only for recursive records.
      --   'Nothing' means that the user did not specify it, which is an error
      --   for recursive records.
  , _recTerminates     :: Maybe Bool
      -- ^ 'Just True' means that unfolding of the recursive record terminates,
      --   'Just False' means that we have no evidence for termination,
      --   and 'Nothing' means we have not run the termination checker yet.
  , _recAbstr          :: IsAbstract
  , _recComp           :: CompKit
  } deriving (Show, Generic)

pattern Record
  :: Nat
  -> Maybe Term
  -> ConHead
  -> Bool
  -> [Dom QName]
  -> Telescope
  -> Maybe [QName]
  -> PositivityCheck
  -> EtaEquality
  -> PatternOrCopattern
  -> Maybe Induction
  -> Maybe Bool
  -> IsAbstract
  -> CompKit
  -> Defn

pattern Record
  { recPars
  , recClause
  , recConHead
  , recNamedCon
  , recFields
  , recTel
  , recMutual
  , recPositivityCheck
  , recEtaEquality'
  , recPatternMatching
  , recInduction
  , recTerminates
  , recAbstr
  , recComp
  } = RecordDefn (RecordData
    recPars
    recClause
    recConHead
    recNamedCon
    recFields
    recTel
    recMutual
    recPositivityCheck
    recEtaEquality'
    recPatternMatching
    recInduction
    recTerminates
    recAbstr
    recComp
  )

data ConstructorData = ConstructorData
  { _conPars   :: Int
      -- ^ Number of parameters.
  , _conArity  :: Int
      -- ^ Number of arguments (excluding parameters).
  , _conSrcCon :: ConHead
      -- ^ Name of (original) constructor and fields. (This might be in a module instance.)
  , _conData   :: QName
      -- ^ Name of datatype or record type.
  , _conAbstr  :: IsAbstract
  , _conPathCons :: !IsPathCons
      -- ^ Is this a path constructor (HIT constructor)
      --   or an ordinary "point" constructor?
  , _conComp   :: CompKit
      -- ^ Cubical composition.
  , _conProj   :: Maybe [QName]
      -- ^ Projections. 'Nothing' if not yet computed.
  , _conForced :: [IsForced]
      -- ^ Which arguments are forced (i.e. determined by the type of the constructor)?
      --   Either this list is empty (if the forcing analysis isn't run), or its length is @conArity@.
  , _conErased :: Maybe [Bool]
      -- ^ Which arguments are erased at runtime (computed during compilation to treeless)?
      --   'True' means erased, 'False' means retained.
      --   'Nothing' if no erasure analysis has been performed yet.
      --   The length of the list is @conArity@.
  , _conErasure :: !Bool
      -- ^ Was @--erasure@ in effect when the constructor was defined?
      --   (This can affect the constructor's type.)
  , _conInline :: !Bool
      -- ^ Shall we translate the constructor on the root of the rhs into copattern matching on the lhs?
      --   Activated by INLINE pragma.
  } deriving (Show, Generic)

pattern Constructor
  :: Int
  -> Int
  -> ConHead
  -> QName
  -> IsAbstract
  -> IsPathCons
  -> CompKit
  -> Maybe [QName]
  -> [IsForced]
  -> Maybe [Bool]
  -> Bool
  -> Bool
  -> Defn
pattern Constructor
  { conPars
  , conArity
  , conSrcCon
  , conData
  , conAbstr
  , conPathCons
  , conComp
  , conProj
  , conForced
  , conErased
  , conErasure
  , conInline
  } = ConstructorDefn (ConstructorData
    conPars
    conArity
    conSrcCon
    conData
    conAbstr
    conPathCons
    conComp
    conProj
    conForced
    conErased
    conErasure
    conInline
  )

data PrimitiveData = PrimitiveData
  { _primAbstr    :: IsAbstract
  , _primName     :: PrimitiveId
  , _primClauses  :: [Clause]
      -- ^ 'null' for primitive functions, @not null@ for builtin functions.
  , _primInv      :: FunctionInverse
      -- ^ Builtin functions can have inverses. For instance, natural number addition.
  , _primCompiled :: Maybe CompiledClauses
      -- ^ 'Nothing' for primitive functions,
      --   @'Just' something@ for builtin functions.
  , _primOpaque   :: IsOpaque
      -- ^ Primitives can also live in opaque blocks.
  } deriving (Show, Generic)

pattern Primitive
  :: IsAbstract
  -> PrimitiveId
  -> [Clause]
  -> FunctionInverse
  -> Maybe CompiledClauses
  -> IsOpaque
  -> Defn
pattern Primitive
  { primAbstr
  , primName
  , primClauses
  , primInv
  , primCompiled
  , primOpaque
  } = PrimitiveDefn (PrimitiveData
    primAbstr
    primName
    primClauses
    primInv
    primCompiled
    primOpaque
  )

data PrimitiveSortData = PrimitiveSortData
  { _primSortName :: BuiltinSort
  , _primSortSort :: Sort
  } deriving (Show, Generic)

pattern PrimitiveSort
  :: BuiltinSort
  -> Sort
  -> Defn
pattern PrimitiveSort
  { primSortName
  , primSortSort
  } = PrimitiveSortDefn (PrimitiveSortData
    primSortName
    primSortSort
  )

-- TODO: lenses for all Defn variants

lensDataOrRecSig :: Lens' Defn DataOrRecSigData
lensDataOrRecSig f = \case
  DataOrRecSigDefn d -> DataOrRecSigDefn <$> f d
  _ -> __IMPOSSIBLE__

lensFunction :: Lens' Defn FunctionData
lensFunction f = \case
  FunctionDefn d -> FunctionDefn <$> f d
  _ -> __IMPOSSIBLE__

lensConstructor :: Lens' Defn ConstructorData
lensConstructor f = \case
  ConstructorDefn d -> ConstructorDefn <$> f d
  _ -> __IMPOSSIBLE__

lensRecord :: Lens' Defn RecordData
lensRecord f = \case
  RecordDefn d -> RecordDefn <$> f d
  _ -> __IMPOSSIBLE__

-- Lenses for Record

lensRecTel :: Lens' RecordData Telescope
lensRecTel f r =
  f (_recTel r) <&> \ tel -> r { _recTel = tel }

lensRecEta :: Lens' RecordData EtaEquality
lensRecEta f r =
  f (_recEtaEquality' r) <&> \ eta -> r { _recEtaEquality' = eta }

-- Pretty printing definitions

instance Pretty Definition where
  pretty Defn{..} =
    "Defn {" <?> vcat
      [ "defArgInfo        =" <?> pshow defArgInfo
      , "defName           =" <?> pretty defName
      , "defType           =" <?> pretty defType
      , "defPolarity       =" <?> pshow defPolarity
      , "defArgOccurrences =" <?> pshow defArgOccurrences
      , "defGeneralizedParams =" <?> pshow defGeneralizedParams
      , "defDisplay        =" <?> pretty defDisplay
      , "defMutual         =" <?> pshow defMutual
      , "defCompiledRep    =" <?> pshow defCompiledRep
      , "defInstance       =" <?> pshow defInstance
      , "defCopy           =" <?> pshow defCopy
      , "defMatchable      =" <?> pshow (Set.toList defMatchable)
      , "defInjective      =" <?> pshow defInjective
      , "defCopatternLHS   =" <?> pshow defCopatternLHS'
      , "theDef            =" <?> pretty theDef ] <+> "}"

instance Pretty Defn where
  pretty = \case
    AxiomDefn _         -> "Axiom"
    DataOrRecSigDefn d  -> pretty d
    GeneralizableVar _  -> "GeneralizableVar"
    AbstractDefn def    -> "AbstractDefn" <?> parens (pretty def)
    FunctionDefn d      -> pretty d
    DatatypeDefn d      -> pretty d
    RecordDefn d        -> pretty d
    ConstructorDefn d   -> pretty d
    PrimitiveDefn d     -> pretty d
    PrimitiveSortDefn d -> pretty d

instance Pretty DataOrRecSigData where
  pretty (DataOrRecSigData n eta) = "DataOrRecSig" <+> pretty n <+> pretty eta

instance Pretty a => Pretty (DataOrRecord' a) where
  pretty = \case
    IsData -> "data"
    IsRecord a -> "record" <+> pretty a

instance Pretty a => Pretty (IsWithFunction a) where
  pretty = \case
    NoWithFunction -> "NoWithFunction"
    WithFunction a -> "WithFunction" <+> pretty a

instance Pretty ProjectionLikenessMissing where
  pretty MaybeProjection = "MaybeProjection"
  pretty NeverProjection = "NeverProjection"

instance Pretty FunctionData where
  pretty (FunctionData
      funClauses
      funCompiled
      funSplitTree
      funTreeless
      _funCovering
      funInv
      funMutual
      funProjection
      funFlags
      funTerminates
      _funExtLam
      funWith
      funIsKanOp
      funOpaque
    ) =
    "Function {" <?> vcat
      [ "funClauses      =" <?> vcat (map pretty funClauses)
      , "funCompiled     =" <?> pretty funCompiled
      , "funSplitTree    =" <?> pretty funSplitTree
      , "funTreeless     =" <?> pretty funTreeless
      , "funInv          =" <?> pretty funInv
      , "funMutual       =" <?> pshow funMutual
      , "funProjection   =" <?> pretty funProjection
      , "funFlags        =" <?> pshow funFlags
      , "funTerminates   =" <?> pshow funTerminates
      , "funWith         =" <?> pretty funWith
      , "funIsKanOp      =" <?> pretty funIsKanOp
      , "funOpaque       =" <?> pshow funOpaque
      ] <?> "}"

instance Pretty DatatypeData where
  pretty (DatatypeData
      dataPars
      dataIxs
      dataClause
      dataCons
      dataSort
      dataMutual
      _dataPositivityCheck
      _dataAbstr
      dataHIT
      _dataTranspIx
      _dataTransp
    ) =
    "Datatype {" <?> vcat
      [ "dataPars       =" <?> pshow dataPars
      , "dataIxs        =" <?> pshow dataIxs
      , "dataClause     =" <?> pretty dataClause
      , "dataCons       =" <?> pshow dataCons
      , "dataSort       =" <?> pretty dataSort
      , "dataMutual     =" <?> pshow dataMutual
      , "dataAbstr      =" <?> pshow dataAbstr
      , "dataHIT        =" <?> pshow dataHIT
      ] <?> "}"

instance Pretty RecordData where
  pretty (RecordData
      recPars
      recClause
      recConHead
      recNamedCon
      recFields
      recTel
      recMutual
      _recPositivityCheck
      recEtaEquality'
      _recPatternMatching
      recInduction
      _recTerminates
      recAbstr
      _recComp
    ) =
    "Record {" <?> vcat
      [ "recPars         =" <?> pshow recPars
      , "recClause       =" <?> pretty recClause
      , "recConHead      =" <?> pretty recConHead
      , "recNamedCon     =" <?> pretty recNamedCon
      , "recFields       =" <?> pretty recFields
      , "recTel          =" <?> pretty recTel
      , "recMutual       =" <?> pshow recMutual
      , "recEtaEquality' =" <?> pshow recEtaEquality'
      , "recInduction    =" <?> pshow recInduction
      , "recAbstr        =" <?> pshow recAbstr
      ] <?> "}"

instance Pretty ConstructorData where
  pretty (ConstructorData
      conPars
      conArity
      conSrcCon
      conData
      conAbstr
      conPathCons
      _conComp
      _conProj
      _conForced
      conErased
      conErasure
      conInline
    ) =
    "Constructor {" <?> vcat
      [ "conPars     =" <?> pshow conPars
      , "conArity    =" <?> pshow conArity
      , "conSrcCon   =" <?> pretty conSrcCon
      , "conData     =" <?> pretty conData
      , "conAbstr    =" <?> pshow conAbstr
      , "conPathCons =" <?> pshow conPathCons
      , "conErased   =" <?> pshow conErased
      , "conErasure  =" <?> pshow conErasure
      , "conInline   =" <?> pshow conInline
      ] <?> "}"

instance Pretty PrimitiveData where
  pretty (PrimitiveData
      primAbstr
      primName
      primClauses
      _primInv
      primCompiled
      primOpaque
      ) =
    "Primitive {" <?> vcat
      [ "primAbstr    =" <?> pshow primAbstr
      , "primName     =" <?> pshow primName
      , "primClauses  =" <?> pshow primClauses
      , "primCompiled =" <?> pshow primCompiled
      , "primOpaque   =" <?> pshow primOpaque
      ] <?> "}"

instance Pretty PrimitiveSortData where
  pretty (PrimitiveSortData primSortName primSortSort) =
    "PrimitiveSort {" <?> vcat
      [ "primSortName =" <?> pshow primSortName
      , "primSortSort =" <?> pshow primSortSort
      ] <?> "}"

instance Pretty Projection where
  pretty Projection{..} =
    "Projection {" <?> vcat
      [ "projProper   =" <?> pretty projProper
      , "projOrig     =" <?> pretty projOrig
      , "projFromType =" <?> pretty projFromType
      , "projIndex    =" <?> pshow projIndex
      , "projLams     =" <?> pretty projLams
      ]

instance Pretty c => Pretty (FunctionInverse' c) where
  pretty NotInjective = "NotInjective"
  pretty (Inverse inv) = "Inverse" <?>
    vcat [ pretty h <+> "->" <?> pretty cs
         | (h, cs) <- Map.toList inv ]

instance Pretty ProjLams where
  pretty (ProjLams args) = pretty args

-- | Is the record type recursive?
recRecursive :: Defn -> Bool
recRecursive (RecordDefn d) = recRecursive_ d
recRecursive _ = __IMPOSSIBLE__

recRecursive_ :: RecordData -> Bool
recRecursive_ RecordData{ _recMutual = Just qs } = not $ null qs
recRecursive_ _ = __IMPOSSIBLE__

recEtaEquality :: Defn -> HasEta
recEtaEquality = theEtaEquality . recEtaEquality'

_recEtaEquality :: RecordData -> HasEta
_recEtaEquality = theEtaEquality . _recEtaEquality'

-- | A template for creating 'Function' definitions, with sensible
-- defaults.
emptyFunctionData :: HasOptions m => m FunctionData
emptyFunctionData = emptyFunctionData_ . optErasure <$> pragmaOptions

emptyFunctionData_ :: Bool -> FunctionData
emptyFunctionData_ erasure = FunctionData
    { _funClauses     = []
    , _funCompiled    = Nothing
    , _funSplitTree   = Nothing
    , _funTreeless    = Nothing
    , _funInv         = NotInjective
    , _funMutual      = Nothing
    , _funProjection  = Left MaybeProjection
    , _funFlags       = SmallSet.fromList [ FunErasure | erasure ]
    , _funTerminates  = Nothing
    , _funExtLam      = Nothing
    , _funWith        = empty
    , _funCovering    = []
    , _funIsKanOp     = Nothing
    , _funOpaque      = TransparentDef
    }

emptyFunction :: HasOptions m => m Defn
emptyFunction = FunctionDefn <$> emptyFunctionData

emptyFunction_ :: Bool -> Defn
emptyFunction_ = FunctionDefn . emptyFunctionData_

funFlag_ :: FunctionFlag -> Lens' FunctionData Bool
funFlag_ flag f def@FunctionData{ _funFlags = flags } =
  f (SmallSet.member flag flags) <&>
  \ b -> def{ _funFlags = (if b then SmallSet.insert else SmallSet.delete) flag flags }

funFlag :: FunctionFlag -> Lens' Defn Bool
funFlag flag f = \case
  FunctionDefn d -> FunctionDefn <$> funFlag_ flag f d
  def            -> f False $> def

funStatic, funInline, funMacro :: Lens' Defn Bool
funStatic       = funFlag FunStatic
funInline       = funFlag FunInline
funMacro        = funFlag FunMacro

funMacro_ :: Lens' FunctionData Bool
funMacro_ = funFlag_ FunMacro

-- | Toggle the 'FunFirstOrder' flag.
funFirstOrder :: Lens' Defn Bool
funFirstOrder = funFlag FunFirstOrder

-- | Toggle the 'FunErasure' flag.
funErasure :: Lens' Defn Bool
funErasure = funFlag FunErasure

-- | Toggle the 'FunAbstract' flag.
funAbstract :: Lens' Defn Bool
funAbstract = funFlag FunAbstract

-- | Toggle the 'FunAbstract' flag.
funAbstr :: Lens' Defn IsAbstract
funAbstr = funAbstract . iso fromBool toBool

-- | Toggle the 'FunAbstract' flag.
funAbstract_ :: Lens' FunctionData Bool
funAbstract_ = funFlag_ FunAbstract

-- | Toggle the 'FunAbstract' flag.
funAbstr_ :: Lens' FunctionData IsAbstract
funAbstr_ = funAbstract_ . iso fromBool toBool

-- | Toggle the 'FunProj' flag.
funProj :: Lens' Defn Bool
funProj = funFlag FunProj

-- | Toggle the 'FunProj' flag.
funProj_ :: Lens' FunctionData Bool
funProj_ = funFlag_ FunProj

isMacro :: Defn -> Bool
isMacro = (^. funMacro)

-- | Checking whether we are dealing with a function yet to be defined.
isEmptyFunction :: Defn -> Bool
isEmptyFunction def =
  case def of
    Function { funClauses = [] } -> True
    _ -> False

isExtendedLambda :: Defn -> Bool
isExtendedLambda def =
  case def of
    Function { funExtLam = Just{} } -> True
    _ -> False

isWithFunction :: Defn -> Bool
isWithFunction def =
  case def of
    Function { funWith = WithFunction{} } -> True
    _ -> False

isCopatternLHS :: Foldable f => f Clause -> Bool
isCopatternLHS = any (any (isJust . A.isProjP) . namedClausePats)

recCon :: Defn -> QName
recCon Record{ recConHead } = conName recConHead
recCon _ = __IMPOSSIBLE__

defIsRecord :: Defn -> Bool
defIsRecord Record{} = True
defIsRecord _        = False

defIsDataOrRecord :: Defn -> Bool
defIsDataOrRecord Record{}   = True
defIsDataOrRecord Datatype{} = True
defIsDataOrRecord _          = False

defConstructors :: Defn -> [QName]
defConstructors Datatype{dataCons = cs} = cs
defConstructors Record{recConHead = c} = [conName c]
defConstructors _ = __IMPOSSIBLE__

newtype Fields = Fields [(C.Name, Type)]
  deriving Null

-- | Did we encounter a simplifying reduction?
--   In terms of CIC, that would be a iota-reduction.
--   In terms of Agda, this is a constructor or literal
--   pattern that matched.
--   Just beta-reduction (substitution) or delta-reduction
--   (unfolding of definitions) does not count as simplifying?

data Simplification = YesSimplification | NoSimplification
  deriving (Eq, Show, Generic)

instance Null Simplification where
  empty = NoSimplification
  null  = (== NoSimplification)

instance Semigroup Simplification where
  YesSimplification <> _ = YesSimplification
  NoSimplification  <> s = s

instance Monoid Simplification where
  mempty = NoSimplification
  mappend = (<>)

data Reduced no yes
  = NoReduction no
  | YesReduction Simplification yes
  deriving Functor

redReturn :: a -> ReduceM (Reduced a' a)
redReturn = return . YesReduction YesSimplification

-- | Conceptually: @redBind m f k = either (return . Left . f) k =<< m@

redBind :: ReduceM (Reduced a a') -> (a -> ReduceM b) ->
           (a' -> ReduceM (Reduced b b')) -> ReduceM (Reduced b b')
redBind ma f k = do
  r <- ma
  case r of
    NoReduction x    -> NoReduction <$> f x
    YesReduction _ y -> k y

-- | Three cases: 1. not reduced, 2. reduced, but blocked, 3. reduced, not blocked.
data IsReduced
  = NotReduced
  | Reduced    (Blocked ())

data MaybeReduced a = MaybeRed
  { isReduced     :: IsReduced
  , ignoreReduced :: a
  }
  deriving (Functor)

instance IsProjElim e => IsProjElim (MaybeReduced e) where
  isProjElim = isProjElim . ignoreReduced

type MaybeReducedArgs = [MaybeReduced (Arg Term)]
type MaybeReducedElims = [MaybeReduced Elim]

notReduced :: a -> MaybeReduced a
notReduced x = MaybeRed NotReduced x

reduced :: Blocked (Arg Term) -> MaybeReduced (Arg Term)
reduced b = MaybeRed (Reduced $ () <$ b) $ ignoreBlocking b

-- | Controlling 'reduce'.
data AllowedReduction
  = ProjectionReductions     -- ^ (Projection and) projection-like functions may be reduced.
  | InlineReductions         -- ^ Functions marked INLINE may be reduced.
  | CopatternReductions      -- ^ Copattern definitions may be reduced.
  | RewriteNoMatchReductions -- ^ The primRewriteNoMatch primitive may be reduced.
  | FunctionReductions       -- ^ Non-recursive functions and primitives may be reduced.
  | RecursiveReductions      -- ^ Even recursive functions may be reduced.
  | LevelReductions          -- ^ Reduce @'Level'@ terms.
  | TypeLevelReductions      -- ^ Allow @allReductions@ in types, even
                             --   if not allowed at term level (used
                             --   by confluence checker)
  | UnconfirmedReductions    -- ^ Functions whose termination has not (yet) been confirmed.
  | NonTerminatingReductions -- ^ Functions that have failed termination checking.
  deriving (Show, Eq, Ord, Enum, Bounded, Ix, Generic)

instance SmallSet.SmallSetElement AllowedReduction

type AllowedReductions = SmallSet AllowedReduction

-- | Not quite all reductions (skip non-terminating reductions)
allReductions :: AllowedReductions
allReductions = SmallSet.delete NonTerminatingReductions reallyAllReductions

reallyAllReductions :: AllowedReductions
reallyAllReductions = SmallSet.total

data ReduceDefs
  = OnlyReduceDefs (Set QName)
  | DontReduceDefs (Set QName)
  deriving Generic

reduceAllDefs :: ReduceDefs
reduceAllDefs = DontReduceDefs empty

locallyReduceDefs :: MonadTCEnv m => ReduceDefs -> m a -> m a
locallyReduceDefs = locallyTC eReduceDefs . const

locallyReduceAllDefs :: MonadTCEnv m => m a -> m a
locallyReduceAllDefs = locallyReduceDefs reduceAllDefs

{-# INLINE shouldReduceDef #-}
shouldReduceDef :: (MonadTCEnv m) => QName -> m Bool
shouldReduceDef f = viewTC eReduceDefs <&> \case
  OnlyReduceDefs defs -> f `Set.member` defs
  DontReduceDefs defs -> not $ f `Set.member` defs

toReduceDefs :: (Bool, [QName]) -> ReduceDefs
toReduceDefs (True,  ns) = OnlyReduceDefs (Data.Set.fromList ns)
toReduceDefs (False, ns) = DontReduceDefs (Data.Set.fromList ns)

fromReduceDefs :: ReduceDefs -> (Bool, [QName])
fromReduceDefs (OnlyReduceDefs ns) = (True,  toList ns)
fromReduceDefs (DontReduceDefs ns) = (False, toList ns)

locallyReconstructed :: MonadTCEnv m => m a -> m a
locallyReconstructed = locallyTC eReconstructed . const $ True

isReconstructed :: (MonadTCEnv m) => m Bool
isReconstructed = viewTC eReconstructed

-- | Primitives

data PrimitiveImpl = PrimImpl Type PrimFun

data PrimFun = PrimFun
  { primFunName           :: QName
  , primFunArity          :: Arity
  , primFunArgOccurrences :: [Occurrence]
    -- ^ See 'defArgOccurrences'.
  , primFunImplementation :: [Arg Term] -> Int -> ReduceM (Reduced MaybeReducedArgs Term)
  }
  deriving Generic

primFun :: QName -> Arity -> ([Arg Term] -> ReduceM (Reduced MaybeReducedArgs Term)) -> PrimFun
primFun q ar imp = PrimFun q ar [] (\args _ -> imp args)

defClauses :: Definition -> [Clause]
defClauses Defn{theDef = Function{funClauses = cs}}   = cs
defClauses Defn{theDef = Primitive{primClauses = cs}} = cs
defClauses _                                          = []

-- | The definition of a data or record type copy (created by a module
--   application), if the given definition is such a copy.
defCopyClause :: Definition -> Maybe Term
defCopyClause Defn{theDef = Datatype{dataClause = v}} = v
defCopyClause Defn{theDef = Record  {recClause  = v}} = v
defCopyClause _ = Nothing

defCompiled :: Definition -> Maybe CompiledClauses
defCompiled Defn{theDef = Function {funCompiled  = mcc}} = mcc
defCompiled Defn{theDef = Primitive{primCompiled = mcc}} = mcc
defCompiled _ = Nothing

-- | How a constant is defined: either it is a data or record type copy,
--   defined by a term ('defCopyClause'), or it is defined by clauses
--   ('defClauses'), possibly with a compiled form ('defCompiled').
--   Never both.
defCopyOrClauses :: Definition -> Either Term ([Clause], Maybe CompiledClauses)
defCopyOrClauses def = case defCopyClause def of
  Just v  -> Left v
  Nothing -> Right (defClauses def, defCompiled def)

defParameters :: Definition -> Maybe Nat
defParameters Defn{theDef = Datatype{dataPars = n}} = Just n
defParameters Defn{theDef = Record  {recPars  = n}} = Just n
defParameters _                                     = Nothing

defInverse :: Definition -> FunctionInverse
defInverse Defn{theDef = Function { funInv  = inv }} = inv
defInverse Defn{theDef = Primitive{ primInv = inv }} = inv
defInverse _                                         = NotInjective

defCompilerPragmas :: BackendName -> Definition -> [CompilerPragma]
defCompilerPragmas b = reverse . fromMaybe [] . Map.lookup b . defCompiledRep
  -- reversed because we add new pragmas to the front of the list

-- | Has the definition failed the termination checker?
defNonterminating :: Definition -> Bool
defNonterminating Defn{theDef = Function{funTerminates = Just False}} = True
defNonterminating _                                                   = False

-- | Has the definition not termination checked or did the check fail?
defTerminationUnconfirmed :: Definition -> Bool
defTerminationUnconfirmed Defn{theDef = Function{funTerminates = Just True}} = False
defTerminationUnconfirmed Defn{theDef = Function{funTerminates = _        }} = True
defTerminationUnconfirmed _ = False

defAbstract :: Definition -> IsAbstract
defAbstract def = case theDef def of
    AxiomDefn _         -> ConcreteDef
    DataOrRecSigDefn _  -> ConcreteDef
    GeneralizableVar _  -> ConcreteDef
    AbstractDefn _      -> AbstractDef
    FunctionDefn d      -> d ^. funAbstr_
    DatatypeDefn d      -> _dataAbstr d
    RecordDefn d        -> _recAbstr d
    ConstructorDefn d   -> _conAbstr d
    PrimitiveDefn d     -> _primAbstr d
    PrimitiveSortDefn _ -> ConcreteDef

defOpaque :: Definition -> IsOpaque
defOpaque d = case theDef d of
    -- These two can be opaque:
    Function{funOpaque=o}     -> o
    Primitive{primOpaque=o}   -> o

    -- Doesn't matter whether or not it's opaque:
    Axiom{}                   -> TransparentDef
    -- Concreteness is orthogonal to opacity:
    AbstractDefn{}            -> TransparentDef

    -- None of these are supported in opaque blocks:
    DataOrRecSig{}            -> TransparentDef
    GeneralizableVar{}        -> TransparentDef
    Datatype{}                -> TransparentDef
    Record{}                  -> TransparentDef
    Constructor{}             -> TransparentDef
    PrimitiveSort{}           -> TransparentDef

defForced :: Definition -> [IsForced]
defForced d = case theDef d of
    Constructor{conForced = fs} -> fs
    Axiom{}                     -> []
    DataOrRecSig{}              -> []
    GeneralizableVar{}          -> []
    AbstractDefn{}              -> []
    Function{}                  -> []
    Datatype{}                  -> []
    Record{}                    -> []
    Primitive{}                 -> []
    PrimitiveSort{}             -> []

----------------------------------------------------------------------------------------------------
-- ** Injectivity
----------------------------------------------------------------------------------------------------

type FunctionInverse = FunctionInverse' Clause
type InversionMap c = Map TermHead [c]

data FunctionInverse' c
  = NotInjective
  | Inverse (InversionMap c)
  deriving (Show, Functor, Generic)

data TermHead = SortHead
              | PiHead
              | ConsHead QName
              | VarHead Nat
              | UnknownHead
  deriving (Eq, Ord, Show, Generic)

instance Pretty TermHead where
  pretty = \ case
    SortHead    -> "SortHead"
    PiHead      -> "PiHead"
    ConsHead q  -> "ConsHead" <+> pretty q
    VarHead i   -> text ("VarHead " ++ show i)
    UnknownHead -> "UnknownHead"

----------------------------------------------------------------------------------------------------
-- ** Mutual blocks
----------------------------------------------------------------------------------------------------

newtype MutualId = MutualId Word32
  deriving (Eq, Ord, Show, Num, Enum, NFData)

instance Pretty MutualId where
  pretty (MutualId i) = pretty i

-- | Map 'MutualId' to 'MutualBlock'.
type MutualBlocks = IntMap MutualBlock

-- | A mutual block of names in the signature.
data MutualBlock = MutualBlock
  { mutualInfo  :: MutualInfo
    -- ^ The original info of the mutual block.
  , mutualNames :: Set QName
  } deriving (Show, Eq, Generic)

instance Null MutualBlock where
  empty = MutualBlock empty empty

----------------------------------------------------------------------------------------------------
-- ** Statistics
----------------------------------------------------------------------------------------------------

-- | 'Statistics' is a collection of arbitrary string counters. The keys
-- that can be found in the map depend on what profiling options were
-- given.
data Statistics = Statistics
  { statTicks :: !(HashMap String (Sum Word64))
    -- ^ Tally counters, which should be added when merging.
  , statMaxes :: !(HashMap String (Max Word64))
    -- ^ Record counters, which
  }
  deriving (Show, Eq, Generic)

instance Semigroup Statistics where
  Statistics a b <> Statistics a' b' = Statistics
    (HMap.unionWith (<>) a a')
    (HMap.unionWith (<>) b b')

instance Null Statistics where
  empty = Statistics empty empty

  null (Statistics a b) = HMap.null a && HMap.null b

instance Monoid Statistics where
  mempty = empty

----------------------------------------------------------------------------------------------------
-- ** Trace
----------------------------------------------------------------------------------------------------

data Call
  = CheckClause Type A.SpineClause
  | CheckLHS A.SpineLHS
  | CheckPattern A.Pattern Telescope Type
  | CheckPatternLinearityType C.Name
  | CheckPatternLinearityValue C.Name
  | CheckLetBinding A.LetBinding
  | InferExpr A.Expr
  | CheckExprCall Comparison A.Expr Type
  | CheckDotPattern A.Expr Term
  | CheckProjection Range QName Type
  | IsTypeCall Comparison A.Expr Sort
  | IsType_ A.Expr
  | InferVar Name
  | InferDef QName
  | CheckArguments A.Expr [NamedArg A.Expr] Type (Maybe Type)
  | CheckMetaSolution Range MetaId Type Term
  | CheckTargetType Range Type Type
  | CheckDataDef Range QName [A.LamBinding] [A.Constructor]
  | CheckRecDef Range QName [A.LamBinding] [A.Constructor]
  | CheckConstructor QName Telescope Sort A.Constructor
  | CheckConArgFitsIn QName Bool Type Sort
  | CheckFunDefCall Range QName Bool
    -- ^ Highlight (interactively) if and only if the boolean is 'True'.
  | CheckPragma Range A.Pragma
  | CheckPrimitive Range QName A.Expr
  | CheckIsEmpty Range Type
  | CheckConfluence QName QName
  | CheckModuleParameters ModuleName A.Telescope
  | CheckWithFunctionType Type
  | CheckSectionApplication Range Erased ModuleName A.ModuleApplication
  | CheckNamedWhere ModuleName
  -- | Checking a clause for confluence with endpoint reductions. Always
  -- @φ ⊢ f vs = rhs@ for now, but we store the simplifications of
    -- @f vs[φ]@ and @rhs[φ]@.
  | CheckIApplyConfluence
      Range  -- ^ Clause range
      QName  -- ^ Function name
      Term   -- ^ (As-is) Function applied to the patterns in this clause
      Term   -- ^ (Simplified) Function applied to the patterns in this clause
      Term   -- ^ (Simplified) clause RHS
      Type   -- ^ (Simplified) clause type
  | CheckLocalRewriteConstraint LocalEquation (Maybe (Closure Call))
  | ScopeCheckExpr C.Expr
  | ScopeCheckDeclaration NiceDeclaration
  | ScopeCheckLHS C.QName C.Pattern
  | NoHighlighting
  | ModuleContents  -- ^ Interaction command: show module contents.
  | SetRange Range  -- ^ used by 'setCurrentRange'
  deriving (Generic, Show)

instance Pretty Call where
    pretty CheckClause{}             = "CheckClause"
    pretty CheckLHS{}                = "CheckLHS"
    pretty CheckPattern{}            = "CheckPattern"
    pretty CheckPatternLinearityType{}  = "CheckPatternLinearityType"
    pretty CheckPatternLinearityValue{} = "CheckPatternLinearityValue"
    pretty InferExpr{}               = "InferExpr"
    pretty CheckExprCall{}           = "CheckExprCall"
    pretty CheckLetBinding{}         = "CheckLetBinding"
    pretty CheckProjection{}         = "CheckProjection"
    pretty IsTypeCall{}              = "IsTypeCall"
    pretty IsType_{}                 = "IsType_"
    pretty InferVar{}                = "InferVar"
    pretty InferDef{}                = "InferDef"
    pretty CheckArguments{}          = "CheckArguments"
    pretty CheckMetaSolution{}       = "CheckMetaSolution"
    pretty CheckTargetType{}         = "CheckTargetType"
    pretty CheckDataDef{}            = "CheckDataDef"
    pretty CheckRecDef{}             = "CheckRecDef"
    pretty CheckConstructor{}        = "CheckConstructor"
    pretty CheckConArgFitsIn{}       = "CheckConArgFitsIn"
    pretty CheckFunDefCall{}         = "CheckFunDefCall"
    pretty CheckPragma{}             = "CheckPragma"
    pretty CheckPrimitive{}          = "CheckPrimitive"
    pretty CheckModuleParameters{}   = "CheckModuleParameters"
    pretty CheckWithFunctionType{}   = "CheckWithFunctionType"
    pretty CheckNamedWhere{}         = "CheckNamedWhere"
    pretty ScopeCheckExpr{}          = "ScopeCheckExpr"
    pretty ScopeCheckDeclaration{}   = "ScopeCheckDeclaration"
    pretty ScopeCheckLHS{}           = "ScopeCheckLHS"
    pretty CheckDotPattern{}         = "CheckDotPattern"
    pretty SetRange{}                = "SetRange"
    pretty CheckSectionApplication{} = "CheckSectionApplication"
    pretty CheckIsEmpty{}            = "CheckIsEmpty"
    pretty CheckConfluence{}         = "CheckConfluence"
    pretty NoHighlighting{}          = "NoHighlighting"
    pretty ModuleContents{}          = "ModuleContents"
    pretty CheckIApplyConfluence{}   = "ModuleContents"
    pretty CheckLocalRewriteConstraint{} = "CheckLocalRewriteConstraint"

instance HasRange Call where
    getRange (CheckClause _ c)                   = getRange c
    getRange (CheckLHS lhs)                      = getRange lhs
    getRange (CheckPattern p _ _)                = getRange p
    getRange (CheckPatternLinearityType x)       = getRange x
    getRange (CheckPatternLinearityValue x)      = getRange x
    getRange (InferExpr e)                       = getRange e
    getRange (CheckExprCall _ e _)               = getRange e
    getRange (CheckLetBinding b)                 = getRange b
    getRange (CheckProjection r _ _)             = r
    getRange (IsTypeCall cmp e s)                = getRange e
    getRange (IsType_ e)                         = getRange e
    getRange (InferVar x)                        = getRange x
    getRange (InferDef f)                        = getRange f
    getRange (CheckArguments fun _ _ _)          = getRange fun
    getRange (CheckMetaSolution r _ _ _)         = r
    getRange (CheckTargetType r _ _)             = r
    getRange (CheckDataDef i _ _ _)              = getRange i
    getRange (CheckRecDef i _ _ _)               = getRange i
    getRange (CheckConstructor _ _ _ c)          = getRange c
    getRange (CheckConArgFitsIn c _ _ _)         = getRange c
    getRange (CheckFunDefCall i _ _)             = getRange i
    getRange (CheckPragma r _)                   = r
    getRange (CheckPrimitive i _ _)              = getRange i
    getRange (CheckModuleParameters _ tel)       = getRange tel
    getRange CheckWithFunctionType{}             = noRange
    getRange (CheckNamedWhere m)                 = getRange m
    getRange (ScopeCheckExpr e)                  = getRange e
    getRange (ScopeCheckDeclaration d)           = getRange d
    getRange (ScopeCheckLHS _ p)                 = getRange p
    getRange (CheckDotPattern e _)               = getRange e
    getRange (SetRange r)                        = r
    getRange (CheckSectionApplication r _ _ _)   = r
    getRange (CheckIsEmpty r _)                  = r
    getRange (CheckConfluence rule1 rule2)       = max (getRange rule1) (getRange rule2)
    getRange NoHighlighting                      = noRange
    getRange ModuleContents                      = noRange
    getRange (CheckIApplyConfluence e _ _ _ _ _) = getRange e
    getRange (CheckLocalRewriteConstraint _ _)   = noRange

----------------------------------------------------------------------------------------------------
-- ** Instance table
----------------------------------------------------------------------------------------------------

-- | Records information about the instances in the signature. Does not
-- deal with local instances.
data InstanceTable = InstanceTable
  { _itableTree   :: DiscrimTree QName
    -- ^ The actual discrimination tree for looking up instances with

  , _itableCounts :: Map QName Int
    -- ^ For profiling, we store the number of instances on a per-class
    -- basis. This lets us compare the result from the discrimination
    -- tree with all the instances in scope, thus informing us how many
    -- validity checks were skipped.
  }
  deriving (Show, Generic)

instance Semigroup InstanceTable where
  InstanceTable t i <> InstanceTable t' i' = InstanceTable
    { _itableTree   = t <> t'
    , _itableCounts = Map.unionWith (+) i i'
    }

instance Monoid InstanceTable where
  mempty = InstanceTable mempty mempty

instance Null InstanceTable where
  empty = mempty
  null (InstanceTable a b) = null a && null b

itableTree :: Lens' InstanceTable (DiscrimTree QName)
itableTree f s = f (_itableTree s) <&> \x -> s { _itableTree = x }

itableCounts :: Lens' InstanceTable (Map QName Int)
itableCounts f s = f (_itableCounts s) <&> \x -> s { _itableCounts = x }

-- | When typechecking something of the following form:
--
--     instance
--       x : _
--       x = y
--
--   it's not yet known where to add @x@, so we add it to a list of
--   unresolved instances and we'll deal with it later.
type TempInstanceTable = (InstanceTable , Set QName)

----------------------------------------------------------------------------------------------------
-- ** Builtin things
----------------------------------------------------------------------------------------------------

data BuiltinSort
  = SortUniv Univ
  | SortOmega Univ
  | SortIntervalUniv
  | SortLevelUniv
  deriving (Show, Eq, Generic)

pattern SortProp, SortSet, SortStrictSet, SortPropOmega, SortSetOmega, SortStrictSetOmega :: BuiltinSort
pattern SortProp           = SortUniv  UProp
pattern SortSet            = SortUniv  UType
pattern SortStrictSet      = SortUniv  USSet
pattern SortPropOmega      = SortOmega UProp
pattern SortSetOmega       = SortOmega UType
pattern SortStrictSetOmega = SortOmega USSet

{-# COMPLETE
  SortProp, SortSet, SortStrictSet,
  SortPropOmega, SortSetOmega, SortStrictSetOmega,
  SortIntervalUniv, SortLevelUniv #-}

data BuiltinDescriptor
  = BuiltinData (TCM Type) [BuiltinId]
  | BuiltinDataCons (TCM Type)
  | BuiltinPrim PrimitiveId (Term -> TCM ())
  | BuiltinSort BuiltinSort
  | BuiltinPostulate Relevance (TCM Type)
  | BuiltinRewriteRelation
  | BuiltinUnknown (Maybe (TCM Type)) (Term -> Type -> TCM ())
    -- ^ Builtin of any kind.
    --   Type can be checked (@Just t@) or inferred (@Nothing@).
    --   The second argument is the hook for the verification function.

data BuiltinInfo =
   BuiltinInfo { builtinName :: BuiltinId
               , builtinDesc :: BuiltinDescriptor }

type BuiltinThings = BuiltinThings' PrimFun
type BuiltinThings' pf = Map SomeBuiltin (Builtin pf)

data Builtin pf
        = Builtin Term
        | Prim pf
        | BuiltinRewriteRelations (Set QName)
            -- ^ @BUILTIN REWRITE@.  We can have several rewrite relations.
    deriving (Show, Functor, Foldable, Traversable, Generic)

----------------------------------------------------------------------------------------------------
-- * Highlighting levels
----------------------------------------------------------------------------------------------------

-- | @ifTopLevelAndHighlightingLevelIs l b m@ runs @m@ when we're
-- type-checking the top-level module (or before we've started doing
-- this) and either the highlighting level is /at least/ @l@ or @b@ is
-- 'True'.

ifTopLevelAndHighlightingLevelIsOr ::
  MonadTCEnv tcm => HighlightingLevel -> Bool -> tcm () -> tcm ()
ifTopLevelAndHighlightingLevelIsOr l b m = do
  e <- askTC
  when ((e ^. eHighlightingLevel) >= l || b) $
    case e ^. eImportStack of
      -- Below the main module.
      (_:_:_) -> pure ()
      -- In or before the top-level module.
      _ -> m

-- | @ifTopLevelAndHighlightingLevelIs l m@ runs @m@ when we're
-- type-checking the top-level module (or before we've started doing
-- this) and the highlighting level is /at least/ @l@.

ifTopLevelAndHighlightingLevelIs ::
  MonadTCEnv tcm => HighlightingLevel -> tcm () -> tcm ()
ifTopLevelAndHighlightingLevelIs l =
  ifTopLevelAndHighlightingLevelIsOr l False

----------------------------------------------------------------------------------------------------
-- * Boolean flag storage
----------------------------------------------------------------------------------------------------

newtype Flags64 = Flags64 Word64 deriving (Eq, Generic, NFData)

{-# INLINE mkFlag #-}
mkFlag :: Int -> Lens' Flags64 Bool
mkFlag !i = \f fs -> f (getFlag i fs) <&> \x -> setFlag i x fs

{-# INLINE setFlag #-}
setFlag :: Int -> Bool -> Flags64 -> Flags64
setFlag i b (Flags64 fs) =
  if b then Flags64 (unsafeShiftL 1 i .|. fs)
       else Flags64 (complement (unsafeShiftL 1 i) .&. fs)

{-# INLINE getFlag #-}
getFlag :: Int -> Flags64 -> Bool
getFlag !i (Flags64 !fs) = toEnum (fromIntegral (unsafeShiftR fs i .&. 1))

----------------------------------------------------------------------------------------------------
-- * Type checking environment
----------------------------------------------------------------------------------------------------


data TCEnv = TCEnv {
    envTCContext      :: !TCContext
  , envActiveProblems :: !(Set ProblemId)
  , envModalEnv       :: !ModalEnv
  , envFlags          :: !Flags64
  , envColdEnv        :: !ColdEnv
  } deriving Generic

data TCContext = TCContext {
    envContext           :: !Context
  , envCurrentCheckpoint :: !CheckpointId
    -- ^ Checkpoints track the evolution of the context as we go
    -- under binders or refine it by pattern matching.
  , envLocalRewriteRules :: LocalRewriteRuleMap
  , envCheckpoints       :: Map CheckpointId Substitution
    -- ^ Keeps the substitution from each previous checkpoint to
    --   the current context.
  , envAppDef :: !(Maybe QName)
        -- ^ We are reducing an application of this function.
        --  (For tracking of incomplete matches.)
  } deriving Generic

data ModalEnv = ModalEnv {
    envRelevance           :: !Relevance
    -- ^ Are we checking an irrelevant argument? (=@Irrelevant@)
    -- Then top-level irrelevant declarations are enabled.
    -- Other value: @Relevant@, then only relevant decls. are available.
  , envQuantity            :: !Quantity
    -- ^ Are we checking a runtime-irrelevant thing? (='Quantity0')
    -- Then runtime-irrelevant things are usable.
  , envLetBindings         :: !LetBindings
  , envAllowedReductions   :: !AllowedReductions
  } deriving Generic


data ColdEnv = ColdEnv {
    envCurrentModule         :: ModuleName
  , envSyntacticEqualityFuel :: !(Strict.Maybe Int)
    -- ^ If this counter is 'Strict.Nothing', then
    -- syntactic equality checking is unrestricted. If it
    -- is zero, then syntactic equality checking is not
    -- run at all. If it is a positive number, then
    -- syntactic equality checking is allowed to run, but
    -- the counter is decreased in the failure
    -- continuation of
    -- 'Agda.TypeChecking.SyntacticEquality.checkSyntacticEquality'.
  , envCurrentPath         :: Maybe FileId
    -- ^ The path to the file that is currently being
    -- type-checked.  'Nothing' if we do not have a file
    -- (like in interactive mode see @CommandLine@).
  , envAnonymousModules    :: [(ModuleName, Nat)] -- ^ anonymous modules and their number of free variables
  , envImportStack         :: [TopLevelModuleName]
    -- ^ The module stack with the entry being the top-level module as
    --   Agda chases modules. It will be empty if there is no main
    --   module, will have a single entry for the top level module, or
    --   more when descending past the main module. This is used to
    --   detect import cycles and in some cases highlighting behavior.
    --   The level of a given module is not necessarily the same as the
    --   length, in the module dependency graph, of the shortest path
    --   from the top-level module; it depends on in which order Agda
    --   chooses to chase dependencies.
  , envMutualBlock         :: !(Maybe MutualId)       -- ^ the current (if any) mutual block
  , envTerminationCheck    :: !(TerminationCheck ())  -- ^ are we inside the scope of a termination pragma
  , envCoverageCheck       :: !CoverageCheck          -- ^ are we inside the scope of a coverage pragma
  , envCheckingWhere       :: !C.WhereClause_
        -- ^ Have we stepped into the where-declarations of a clause?
        --   Everything under a @where@ will be checked with this flag on.
  , envUnquoteProblem      :: !(Maybe ProblemId)
    -- ^ If inside a `runUnquoteM` call, stores the top-level problem id assigned to the
    --   invokation. We use this to decide which instance constraints originate from the
    --   current call and which come from the outside, for the purpose of a
    --   `solveInstanceConstraints` inside `noConstraints` only failing for local instance
    --   constraints.
  , envAbstractMode        :: !AbstractMode
        -- ^ When checking the typesignature of a public definition
        --   or the body of a non-abstract definition this is true.
        --   To prevent information about abstract things leaking
        --   outside the module.
  , envRange :: Range
  , envHighlightingRange :: Range
        -- ^ Interactive highlighting uses this range rather
        --   than 'envRange'.
  , envClause :: IPClause
        -- ^ What is the current clause we are type-checking?
        --   Will be recorded in interaction points in this clause.
  , envCall  :: Maybe (Closure Call)
        -- ^ what we're doing at the moment
  , envHighlightingLevel  :: !HighlightingLevel
        -- ^ Set to 'None' when imported modules are
        --   type-checked.
  , envHighlightingMethod :: !HighlightingMethod
  , envExpandLast :: !ExpandHidden
        -- ^ When type-checking an alias f=e, we do not want
        -- to insert hidden arguments in the end, because
        -- these will become unsolved metas.
  , envSimplification :: !Simplification
        -- ^ Did we encounter a simplification (proper match)
        --   during the current reduction process?
  , envReduceDefs :: !ReduceDefs
  , envInjectivityDepth :: !Int
        -- ^ Injectivity can cause non-termination for unsolvable contraints
        --   (#431, #3067). Keep a limit on the nesting depth of injectivity
        --   uses.
  , envUnquoteFlags :: !UnquoteFlags
  , envInstanceDepth :: !Int
      -- ^ Until we get a termination checker for instance search (#1743) we
      --   limit the search depth to ensure termination.
  , envPrintingPatternLambdas :: [QName]
        -- ^ #3004: pattern lambdas with copatterns may refer to themselves. We
        --   don't have a good story for what to do in this case, but at least
        --   printing shouldn't loop. Here we keep track of which pattern lambdas
        --   we are currently in the process of printing.
  , envGeneralizeMetas :: !DoGeneralize
        -- ^ Should new metas generalized over.
  , envGeneralizedVars :: !(Map QName GeneralizedValue)
        -- ^ Values for used generalizable variables.
  , envActiveBackendName :: !(Maybe BackendName)
        -- ^ Is some backend active at the moment, and if yes, which?
        --   NB: we only store the 'BackendName' here, otherwise
        --   @instance Data TEnv@ is not derivable.
        --   The actual backend can be obtained from the name via 'stBackends'.
  , envCurrentOpaqueId :: !(Maybe OpaqueId)
        -- ^ Unique identifier of the opaque block we are
        -- currently under, if any. Used by the scope checker
        -- (to associate definitions to blocks), and by the type
        -- checker (for unfolding control).
  , envChasePrefix :: !(Maybe String)
    -- ^ A string to be used as the prefix for module chasing
    -- (Checking, Loading, etc.) messages. If unset, the length
    -- of the import stack is used.
  } deriving Generic

-- Bool Flags
----------------------------------------------------------------------------------------------------

{-# INLINE envReconstructed #-}
envReconstructed :: Lens' Flags64 Bool
envReconstructed = mkFlag 0

-- | When @True@, the conversion checker will consider
--   all term constructors as injective, including
--   blocked function applications and metas. Warning:
--   this should only be used when not assigning any
--   metas (e.g. when @envAssignMetas@ is @False@ or
--   when running @pureEqualTerms@) or else we get
--   non-unique meta solutions.
{-# INLINE envCompareBlocked #-}
envCompareBlocked :: Lens' Flags64 Bool
envCompareBlocked = mkFlag 1

-- | When @True@, types will be omitted from printed pi types if they
--   can be inferred.
{-# INLINE envPrintDomainFreePi #-}
envPrintDomainFreePi :: Lens' Flags64 Bool
envPrintDomainFreePi = mkFlag 2

-- | When @True@, throw away meta numbers and meta elims.
--   This is used for reifying terms for feeding into the
--   user's source code, e.g., for the interaction tactics @solveAll@.
{-# INLINE envPrintMetasBare #-}
envPrintMetasBare :: Lens' Flags64 Bool
envPrintMetasBare = mkFlag 3

-- | Used by the scope checker to make sure that certain forms
--   of expressions are not used inside dot patterns: extended
--   lambdas and let-expressions.
{-# INLINE envInsideDotPattern #-}
envInsideDotPattern :: Lens' Flags64 Bool
envInsideDotPattern = mkFlag 4

{-# INLINE envIsDebugPrinting #-}
envIsDebugPrinting :: Lens' Flags64 Bool
envIsDebugPrinting = mkFlag 5

-- | Use call-by-need evaluation for reductions.
{-# INLINE envCallByNeed #-}
envCallByNeed :: Lens' Flags64 Bool
envCallByNeed = mkFlag 6

-- | are we inside a make-case (if so, ignore forcing analysis in unifier)
{-# INLINE envMakeCase #-}
envMakeCase :: Lens' Flags64 Bool
envMakeCase = mkFlag 7

-- | Are we currently in the process of solving active constraints?
{-# INLINE envSolvingConstraints #-}
envSolvingConstraints :: Lens' Flags64 Bool
envSolvingConstraints = mkFlag 8

-- | Are we allowed to assign metas?
{-# INLINE envAssignMetas #-}
envAssignMetas :: Lens' Flags64 Bool
envAssignMetas = mkFlag 9

-- | Is the \"hard\" compile-time mode enabled? In
-- this mode the quantity component of the environment
-- is always zero, and every new definition is treated
-- as erased.
{-# INLINE envHardCompileTimeMode #-}
envHardCompileTimeMode :: Lens' Flags64 Bool
envHardCompileTimeMode = mkFlag 10

-- | Are we currently case-splitting on a strict
--   datatype (i.e. in SSet)? If yes, the
--   pattern-matching unifier will solve reflexive
--   equations even --without-K.
{-# INLINE envSplitOnStrict #-}
envSplitOnStrict :: Lens' Flags64 Bool
envSplitOnStrict = mkFlag 11

-- | Sometimes we want to disable display forms.
{-# INLINE envDisplayFormsEnabled #-}
envDisplayFormsEnabled :: Lens' Flags64 Bool
envDisplayFormsEnabled = mkFlag 12

-- | Fold let-bindings when printing terms (default: True)
{-# INLINE envFoldLetBindings #-}
envFoldLetBindings :: Lens' Flags64 Bool
envFoldLetBindings = mkFlag 13

-- | Are we currently computing the overlap between
--   two rewrite rules for the purpose of confluence checking?
{-# INLINE envConflComputingOverlap #-}
envConflComputingOverlap :: Lens' Flags64 Bool
envConflComputingOverlap = mkFlag 14

-- | Are we currently in the process of executing an
--   elaborate-and-give interactive command?
{-# INLINE envCurrentlyElaborating #-}
envCurrentlyElaborating :: Lens' Flags64 Bool
envCurrentlyElaborating = mkFlag 15

-- | Are we working on types? Turned on by 'workOnTypes'.
{-# INLINE envWorkingOnTypes #-}
envWorkingOnTypes :: Lens' Flags64 Bool
envWorkingOnTypes = mkFlag 16

-- | Are we doing pure conversion?
{-# INLINE envPureConversion #-}
envPureConversion :: Lens' Flags64 Bool
envPureConversion = mkFlag 17

-- | Are we doing implicit importing of primitive modules?
{-# INLINE envImplPrimitiveImporting #-}
envImplPrimitiveImporting :: Lens' Flags64 Bool
envImplPrimitiveImporting = mkFlag 18

-- | Are we in a heterogeneous comparison?
--   Set by 'compareElims' when it passes an irrelevant argument that
--   the codomain depends on under @--experimental-irrelevance@:
--   from then on, the type at which we compare is only shape-equal
--   to the actual types of the compared terms, so meta variable
--   assignment has to check the type of the solution (issue #2595).
{-# INLINE envHeterogeneous #-}
envHeterogeneous :: Lens' Flags64 Bool
envHeterogeneous = mkFlag 19

-- | Choose between behavior in pure conversion and impure conversion.
--   The first branch is the impure case.
ifImpureConv :: TCM a -> TCM a -> TCM a
ifImpureConv impure pure = viewTC ePureConversion >>= \case
  True -> pure
  _    -> impure
{-# INLINE ifImpureConv #-}

-- Initial environment
----------------------------------------------------------------------------------------------------

initEnvFlags :: Flags64
initEnvFlags = Flags64 0
  & envAssignMetas           .~ True
  & envSolvingConstraints    .~ False
  & envReconstructed         .~ False
  & envCompareBlocked        .~ False
  & envPrintDomainFreePi     .~ False
  & envPrintMetasBare        .~ False
  & envInsideDotPattern      .~ False
  & envIsDebugPrinting       .~ False
  & envCallByNeed            .~ True
  & envConflComputingOverlap .~ False
  & envCurrentlyElaborating  .~ False
  & envHardCompileTimeMode   .~ False
  & envSplitOnStrict         .~ False
  & envDisplayFormsEnabled   .~ True
  & envFoldLetBindings       .~ True
  & envMakeCase              .~ False
  & envPureConversion        .~ False
  & envImplPrimitiveImporting    .~ False
  & envHeterogeneous         .~ False

initTCContext :: TCContext
initTCContext = TCContext {
    envContext             = CxEmpty
  , envCurrentCheckpoint   = 0
  , envCheckpoints         = Map.singleton 0 IdS
  , envLocalRewriteRules   = empty
  , envAppDef              = Nothing
  }

initModalEnv :: ModalEnv
initModalEnv = ModalEnv {
    envRelevance           = unitRelevance
  , envQuantity            = unitQuantity
  , envLetBindings         = Map.empty
  , envAllowedReductions   = allReductions
  }

initColdEnv :: ColdEnv
initColdEnv = ColdEnv {
    envCurrentModule         = noModuleName
  , envCurrentPath           = Nothing
  , envSyntacticEqualityFuel = Strict.Nothing
  , envAnonymousModules      = []
  , envImportStack           = []
  , envMutualBlock           = Nothing
  , envTerminationCheck      = TerminationCheck
  , envCoverageCheck         = YesCoverageCheck
  , envCheckingWhere         = C.NoWhere_
  , envUnquoteProblem        = Nothing
  , envAbstractMode          = ConcreteMode
  -- Andreas, 2013-02-21:  This was 'AbstractMode' until now.
  -- However, top-level checks for mutual blocks, such as
  -- constructor-headedness, should not be able to look into
  -- abstract definitions unless abstract themselves.
  -- (See also discussion on issue 796.)
  -- The initial mode should be 'ConcreteMode', ensuring you
  -- can only look into abstract things in an abstract
  -- definition (which sets 'AbstractMode').
  , envRange                  = noRange
  , envHighlightingRange      = noRange
  , envClause                 = IPNoClause
  , envCall                   = Nothing
  , envHighlightingLevel      = None
  , envHighlightingMethod     = Indirect
  , envExpandLast             = ExpandLast
  , envSimplification         = NoSimplification
  , envReduceDefs             = reduceAllDefs
  , envInjectivityDepth       = 0
  , envUnquoteFlags           = defaultUnquoteFlags
  , envInstanceDepth          = 0
  , envPrintingPatternLambdas = []
  , envGeneralizeMetas        = NoGeneralize
  , envGeneralizedVars        = Map.empty
  , envActiveBackendName      = Nothing
  , envCurrentOpaqueId        = Nothing
  , envChasePrefix            = Nothing
  }

initEnv :: TCEnv
initEnv = TCEnv {
    envTCContext      = initTCContext
  , envFlags          = initEnvFlags
  , envActiveProblems = Set.empty
  , envModalEnv       = initModalEnv
  , envColdEnv        = initColdEnv
  }


-- * e-prefixed lenses
----------------------------------------------------------------------------------------------------

{-# INLINE eUnquoteProblem #-}
eUnquoteProblem :: Lens' TCEnv (Maybe ProblemId)
eUnquoteProblem = \f e ->
  f (envUnquoteProblem (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e){envUnquoteProblem = x}}

{-# INLINE eClause #-}
eClause :: Lens' TCEnv IPClause
eClause = \f e ->
  f (envClause (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e){envClause = x}}

{-# INLINE eSyntacticEqualityFuel #-}
eSyntacticEqualityFuel :: Lens' TCEnv (Strict.Maybe Int)
eSyntacticEqualityFuel = \f e ->
  f (envSyntacticEqualityFuel (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e) {envSyntacticEqualityFuel = x}}

{-# INLINE eCurrentOpaqueId #-}
eCurrentOpaqueId :: Lens' TCEnv (Maybe OpaqueId)
eCurrentOpaqueId = \f e ->
  f (envCurrentOpaqueId (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e){envCurrentOpaqueId = x}}

{-# INLINE eChasePrefix #-}
eChasePrefix :: Lens' TCEnv (Maybe String)
eChasePrefix = \f e ->
  f (envChasePrefix (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e){envChasePrefix = x}}

{-# INLINE eContext #-}
eContext :: Lens' TCEnv Context
eContext = \f e ->
  f (envContext (envTCContext e)) <&> \ !x -> e {envTCContext = (envTCContext e){envContext = x}}

{-# INLINE eLetBindings #-}
eLetBindings :: Lens' TCEnv LetBindings
eLetBindings = \f e ->
  f (envLetBindings (envModalEnv e)) <&> \ !x -> e {envModalEnv = (envModalEnv e){envLetBindings = x}}

{-# INLINE eCurrentModule #-}
eCurrentModule :: Lens' TCEnv ModuleName
eCurrentModule = \f e ->
  f (envCurrentModule (envColdEnv e)) <&> \ !x -> e {envColdEnv = (envColdEnv e){envCurrentModule = x}}

{-# INLINE eCurrentPath #-}
eCurrentPath :: Lens' TCEnv (Maybe FileId)
eCurrentPath = \f e ->
  f (envCurrentPath $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envCurrentPath = x }}

{-# INLINE eAnonymousModules #-}
eAnonymousModules :: Lens' TCEnv [(ModuleName, Nat)]
eAnonymousModules = \f e ->
  f (envAnonymousModules $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e) {envAnonymousModules = x }}

{-# INLINE eImportStack #-}
eImportStack :: Lens' TCEnv [TopLevelModuleName]
eImportStack = \f e ->
  f (envImportStack $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envImportStack = x }}

{-# INLINE eMutualBlock #-}
eMutualBlock :: Lens' TCEnv (Maybe MutualId)
eMutualBlock = \f e ->
  f (envMutualBlock $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envMutualBlock = x }}

{-# INLINE eTerminationCheck #-}
eTerminationCheck :: Lens' TCEnv (TerminationCheck ())
eTerminationCheck = \f e ->
  f (envTerminationCheck $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e) { envTerminationCheck = x }}

{-# INLINE eCoverageCheck #-}
eCoverageCheck :: Lens' TCEnv CoverageCheck
eCoverageCheck = \f e ->
  f (envCoverageCheck $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envCoverageCheck = x }}

{-# INLINE eCheckingWhere #-}
eCheckingWhere :: Lens' TCEnv C.WhereClause_
eCheckingWhere = \f e ->
  f (envCheckingWhere $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envCheckingWhere = x }}

{-# INLINE eActiveProblems #-}
eActiveProblems :: Lens' TCEnv (Set ProblemId)
eActiveProblems = \f e ->
  f (envActiveProblems e) <&> \ !x -> e { envActiveProblems = x }

{-# INLINE eAbstractMode #-}
eAbstractMode :: Lens' TCEnv AbstractMode
eAbstractMode = \f e ->
  f (envAbstractMode $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envAbstractMode = x }}

{-# INLINE eRelevance #-}
eRelevance :: Lens' TCEnv Relevance
eRelevance = \f e ->
  f (envRelevance $ envModalEnv e) <&> \ !x -> e {envModalEnv = (envModalEnv e){ envRelevance = x }}

{-# INLINE eRange #-}
eRange :: Lens' TCEnv Range
eRange = \f e -> f (envRange $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envRange = x }}

{-# INLINE eHighlightingRange #-}
eHighlightingRange :: Lens' TCEnv Range
eHighlightingRange = \f e ->
  f (envHighlightingRange $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envHighlightingRange = x }}

{-# INLINE eCall #-}
eCall :: Lens' TCEnv (Maybe (Closure Call))
eCall = \f e -> f (envCall $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envCall = x }}

{-# INLINE eHighlightingLevel #-}
eHighlightingLevel :: Lens' TCEnv HighlightingLevel
eHighlightingLevel = \f e ->
  f (envHighlightingLevel $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envHighlightingLevel = x }}

{-# INLINE eHighlightingMethod #-}
eHighlightingMethod :: Lens' TCEnv HighlightingMethod
eHighlightingMethod = \f e ->
  f (envHighlightingMethod $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envHighlightingMethod = x }}

{-# INLINE eExpandLast #-}
eExpandLast :: Lens' TCEnv ExpandHidden
eExpandLast = \f e ->
  f (envExpandLast $ envColdEnv e) <&> \ !x -> e {envColdEnv = (envColdEnv e){ envExpandLast = x }}

{-# INLINE eExpandLastBool #-}
eExpandLastBool :: Lens' TCEnv Bool
eExpandLastBool = \f e ->
  f (isExpandLast $ envExpandLast $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envExpandLast = toExpandLast x }}

{-# INLINE eAppDef #-}
eAppDef :: Lens' TCEnv (Maybe QName)
eAppDef = \f e ->
  f (envAppDef $ envTCContext e) <&> \ x -> e {envTCContext = (envTCContext e){ envAppDef = x }}

{-# INLINE eSimplification #-}
eSimplification :: Lens' TCEnv Simplification
eSimplification = \f e ->
  f (envSimplification $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envSimplification = x }}

{-# INLINE eAllowedReductions #-}
eAllowedReductions :: Lens' TCEnv AllowedReductions
eAllowedReductions = \f e ->
  f (envAllowedReductions $ envModalEnv e) <&> \ x -> e {envModalEnv = (envModalEnv e) {envAllowedReductions = x }}

{-# INLINE eReduceDefs #-}
eReduceDefs :: Lens' TCEnv ReduceDefs
eReduceDefs = \f e ->
  f (envReduceDefs $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envReduceDefs = x }}

{-# INLINE eReduceDefsPair #-}
eReduceDefsPair :: Lens' TCEnv (Bool, [QName])
eReduceDefsPair = \f e ->
  f (fromReduceDefs $ envReduceDefs $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envReduceDefs = toReduceDefs x }}

{-# INLINE eInjectivityDepth #-}
eInjectivityDepth :: Lens' TCEnv Int
eInjectivityDepth = \f e ->
  f (envInjectivityDepth $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envInjectivityDepth = x }}

{-# INLINE eUnquoteFlags #-}
eUnquoteFlags :: Lens' TCEnv UnquoteFlags
eUnquoteFlags = \f e ->
  f (envUnquoteFlags $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envUnquoteFlags = x }}

{-# INLINE eInstanceDepth #-}
eInstanceDepth :: Lens' TCEnv Int
eInstanceDepth = \f e ->
  f (envInstanceDepth $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envInstanceDepth = x }}

{-# INLINE ePrintingPatternLambdas #-}
ePrintingPatternLambdas :: Lens' TCEnv [QName]
ePrintingPatternLambdas = \f e ->
  f (envPrintingPatternLambdas $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envPrintingPatternLambdas = x }}

{-# INLINE eCurrentCheckpoint #-}
eCurrentCheckpoint :: Lens' TCEnv CheckpointId
eCurrentCheckpoint = \f e ->
  f (envCurrentCheckpoint $ envTCContext e) <&> \ x -> e {envTCContext = (envTCContext e){ envCurrentCheckpoint = x }}

{-# INLINE eLocalRewriteRules #-}
eLocalRewriteRules :: Lens' TCEnv LocalRewriteRuleMap
eLocalRewriteRules = \f e ->
  f (envLocalRewriteRules $ envTCContext e) <&> \ x -> e {envTCContext = (envTCContext e){ envLocalRewriteRules = x }}

{-# INLINE eCheckpoints #-}
eCheckpoints :: Lens' TCEnv (Map CheckpointId Substitution)
eCheckpoints = \f e ->
  f (envCheckpoints $ envTCContext e) <&> \ x -> e {envTCContext = (envTCContext e){ envCheckpoints = x }}

{-# INLINE eGeneralizeMetas #-}
eGeneralizeMetas :: Lens' TCEnv DoGeneralize
eGeneralizeMetas = \f e ->
  f (envGeneralizeMetas $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envGeneralizeMetas = x }}

{-# INLINE eGeneralizedVars #-}
eGeneralizedVars :: Lens' TCEnv (Map QName GeneralizedValue)
eGeneralizedVars = \f e ->
  f (envGeneralizedVars $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envGeneralizedVars = x }}

{-# INLINE eActiveBackendName #-}
eActiveBackendName :: Lens' TCEnv (Maybe BackendName)
eActiveBackendName = \f e ->
  f (envActiveBackendName $ envColdEnv e) <&> \ x -> e {envColdEnv = (envColdEnv e){ envActiveBackendName = x }}

{-# INLINE eQuantity #-}
eQuantity :: Lens' TCEnv Quantity
eQuantity = \f e ->
  f (envQuantity $ envModalEnv e) <&> \ x -> e {envModalEnv = (envModalEnv e){ envQuantity = x }}

----------------------------------------------------------------------------------------------------

{-# INLINE mkEnvFlag #-}
mkEnvFlag :: Int -> Lens' TCEnv Bool
mkEnvFlag i = \f s ->
  let old = getFlag i (envFlags s) in
  f old <&> \b ->
    -- avoiding copy on unchanged flags
    if b == old then s else s {envFlags = setFlag i b (envFlags s)}

{-# INLINE eReconstructed #-}
eReconstructed :: Lens' TCEnv Bool
eReconstructed = mkEnvFlag 0

{-# INLINE eCompareBlocked #-}
eCompareBlocked :: Lens' TCEnv Bool
eCompareBlocked = mkEnvFlag 1

{-# INLINE ePrintDomainFreePi #-}
ePrintDomainFreePi :: Lens' TCEnv Bool
ePrintDomainFreePi = mkEnvFlag 2

{-# INLINE ePrintMetasBare #-}
ePrintMetasBare :: Lens' TCEnv Bool
ePrintMetasBare = mkEnvFlag 3

{-# INLINE eInsideDotPattern #-}
eInsideDotPattern :: Lens' TCEnv Bool
eInsideDotPattern = mkEnvFlag 4

{-# INLINE eIsDebugPrinting #-}
eIsDebugPrinting :: Lens' TCEnv Bool
eIsDebugPrinting = mkEnvFlag 5

{-# INLINE eCallByNeed #-}
eCallByNeed :: Lens' TCEnv Bool
eCallByNeed = mkEnvFlag 6

{-# INLINE eMakeCase #-}
eMakeCase :: Lens' TCEnv Bool
eMakeCase = mkEnvFlag 7

{-# INLINE eSolvingConstraints #-}
eSolvingConstraints :: Lens' TCEnv Bool
eSolvingConstraints = mkEnvFlag 8

{-# INLINE eAssignMetas #-}
eAssignMetas :: Lens' TCEnv Bool
eAssignMetas = mkEnvFlag 9

{-# INLINE eHardCompileTimeMode #-}
eHardCompileTimeMode :: Lens' TCEnv Bool
eHardCompileTimeMode = mkEnvFlag 10

{-# INLINE eSplitOnStrict #-}
eSplitOnStrict :: Lens' TCEnv Bool
eSplitOnStrict = mkEnvFlag 11

{-# INLINE eDisplayFormsEnabled #-}
eDisplayFormsEnabled :: Lens' TCEnv Bool
eDisplayFormsEnabled = mkEnvFlag 12

{-# INLINE eFoldLetBindings #-}
eFoldLetBindings :: Lens' TCEnv Bool
eFoldLetBindings = mkEnvFlag 13

{-# INLINE eConflComputingOverlap #-}
eConflComputingOverlap :: Lens' TCEnv Bool
eConflComputingOverlap = mkEnvFlag 14

{-# INLINE eCurrentlyElaborating #-}
eCurrentlyElaborating :: Lens' TCEnv Bool
eCurrentlyElaborating = mkEnvFlag 15

{-# INLINE eWorkingOnTypes #-}
eWorkingOnTypes :: Lens' TCEnv Bool
eWorkingOnTypes = mkEnvFlag 16

{-# INLINE ePureConversion #-}
ePureConversion :: Lens' TCEnv Bool
ePureConversion = mkEnvFlag 17

{-# INLINE eImplPrimitiveImporting #-}
eImplPrimitiveImporting :: Lens' TCEnv Bool
eImplPrimitiveImporting = mkEnvFlag 18

{-# INLINE eHeterogeneous #-}
eHeterogeneous :: Lens' TCEnv Bool
eHeterogeneous = mkEnvFlag 19


----------------------------------------------------------------------------------------------------



{-# INLINE eQuantityZeroHardCompile #-}
-- | Note that this lens does not satisfy all lens laws: If hard
-- compile-time mode is enabled, then quantities other than zero are
-- replaced by '__IMPOSSIBLE__'.
eQuantityZeroHardCompile :: Lens' TCEnv Quantity
eQuantityZeroHardCompile f e =
  if e ^. eHardCompileTimeMode
    then f (check (e ^. eQuantity)) <&> \ !x -> e & eQuantity .~ check x
    else f (e ^. eQuantity) <&> \ !x -> e & eQuantity .~ x
  where
  check q
    | hasQuantity0 q = q
    | otherwise      = __IMPOSSIBLE__

----------------------------------------------------------------------------------------------------

class LensTCEnv a where
  lensTCEnv :: Lens' a TCEnv

instance LensTCEnv TCEnv where
  lensTCEnv = id

data UnquoteFlags = UnquoteFlags { _unquoteNormalise :: Bool }
  deriving Generic

defaultUnquoteFlags :: UnquoteFlags
defaultUnquoteFlags = UnquoteFlags
  { _unquoteNormalise = False }

unquoteNormalise :: Lens' UnquoteFlags Bool
unquoteNormalise f e = f (_unquoteNormalise e) <&> \ x -> e { _unquoteNormalise = x }

eUnquoteNormalise :: Lens' TCEnv Bool
eUnquoteNormalise = eUnquoteFlags . unquoteNormalise

{-# SPECIALISE currentModality :: TCM Modality #-}
-- | The current modality.
--   Note that the returned cohesion component is always 'unitCohesion'.
currentModality :: MonadTCEnv m => m Modality
currentModality = do
  r <- viewTC eRelevance
  q <- viewTC eQuantityZeroHardCompile
  return Modality
    { modRelevance = r
    , modPolarity  = defaultPolarity
    , modQuantity  = q
    , modCohesion  = unitCohesion
    }

----------------------------------------------------------------------------------------------------
-- ** Let bindings
----------------------------------------------------------------------------------------------------

type LetBindings = Map Name (Open LetBinding)

data LetBinding = LetBinding
  { letAxiom  :: IsAxiom    -- ^ Does this let binding origin from a 'LetAxiom'?
  , letOrigin :: Origin
  , letTerm   :: Term
  , letType   :: Dom Type
  }
  deriving (Show, Generic)

onLetBindingType :: (Dom Type -> Dom Type) -> LetBinding -> LetBinding
onLetBindingType f b = b { letType = f $ letType b }

data IsAxiom
  = YesAxiom
  | NoAxiom
  deriving (Eq, Show, Generic)

----------------------------------------------------------------------------------------------------
-- ** Abstract mode
----------------------------------------------------------------------------------------------------

data AbstractMode
  = AbstractMode        -- ^ Abstract things in the current module can be accessed.
  | ConcreteMode        -- ^ No abstract things can be accessed.
  | IgnoreAbstractMode  -- ^ All abstract things can be accessed.
  deriving (Show, Eq, Generic)

aDefToMode :: IsAbstract -> AbstractMode
aDefToMode AbstractDef = AbstractMode
aDefToMode ConcreteDef = ConcreteMode

aModeToDef :: AbstractMode -> Maybe IsAbstract
aModeToDef AbstractMode = Just AbstractDef
aModeToDef ConcreteMode = Just ConcreteDef
aModeToDef _ = Nothing

----------------------------------------------------------------------------------------------------
-- ** Opaque blocks
----------------------------------------------------------------------------------------------------

-- | A block of opaque definitions.
data OpaqueBlock = OpaqueBlock
  { opaqueId        :: {-# UNPACK #-} !OpaqueId
    -- ^ Unique identifier for this block.
  , opaqueUnfolding :: HashSet QName
    -- ^ Set of names we are allowed to unfold. After scope-checking,
    -- this set should be transitively closed.
  , opaqueDecls     :: HashSet QName
    -- ^ Declarations contained in this abstract block.
  , opaqueParent    :: Maybe OpaqueId
    -- ^ Pointer to an enclosing opaque block, if one exists.
  , opaqueRange     :: Range
    -- ^ Where is this opaque block?
  } deriving (Show, Generic)

instance Pretty OpaqueBlock where
  pretty (OpaqueBlock _ uf ds p _) = vcat
    $ [ "opaque (extends " <> pretty p <> ") {"
      , nest 2 "unfolds"
      ]
    ++ [ nest 4 (pretty n <> ",") | n <- List.sort $ HashSet.toList uf ]
         -- Andreas, 2023-08-10, https://github.com/agda/agda/pull/6628#discussion_r1285078454
         -- The HashSet.toList is non-deterministic, order may depend on version of @hashable@.
         -- Thus, we sort the list, so that the output isn't dependent on the specific build.
    ++ [ nest 2 "declares" ]
    ++ [ nest 4 (pretty n <+> ": _") | n <- List.sort $ HashSet.toList ds ]
    ++ [ "}" ]

instance Eq OpaqueBlock where
  xs == ys = opaqueId xs == opaqueId ys

instance Hashable OpaqueBlock where
  hashWithSalt s = hashWithSalt s . opaqueId

----------------------------------------------------------------------------------------------------
-- ** Insertion of implicit arguments
----------------------------------------------------------------------------------------------------

data ExpandHidden
  = ExpandLast      -- ^ Add implicit arguments in the end until type is no longer hidden 'Pi'.
  | DontExpandLast  -- ^ Do not append implicit arguments.
  | ReallyDontExpandLast -- ^ Makes 'doExpandLast' have no effect. Used to avoid implicit insertion of arguments to metavariables.
  deriving (Eq, Generic)

isExpandLast :: ExpandHidden -> Bool
isExpandLast ExpandLast           = True
isExpandLast DontExpandLast       = False
isExpandLast ReallyDontExpandLast = False

isDontExpandLast :: ExpandHidden -> Bool
isDontExpandLast = not . isExpandLast

toExpandLast :: Bool -> ExpandHidden
toExpandLast True  = ExpandLast
toExpandLast False = DontExpandLast

data CandidateKind
  = LocalCandidate
  | GlobalCandidate QName
  deriving (Show, Generic)

-- | A candidate solution for an instance meta is a term with its type.
--   It may be the case that the candidate is not fully applied yet or
--   of the wrong type, hence the need for the type.
data Candidate  = Candidate
  { candidateKind    :: CandidateKind
  , candidateTerm    :: Term
  , candidateType    :: Type
  , candidateOverlap :: OverlapMode
  }
  deriving (Show, Generic)

instance Free Candidate where
  freeVars c = expand \ret -> case c of
    Candidate _ t u _ -> ret $ freeVars (t, u)

instance HasOverlapMode Candidate where
  lensOverlapMode f x = f (candidateOverlap x) <&> \m -> x{ candidateOverlap = m }

----------------------------------------------------------------------------------------------------
-- ** Checking arguments
----------------------------------------------------------------------------------------------------

data CheckedArg = CheckedArg
  { caElim        :: Elim
      -- ^ Checked and inserted argument.
  , caRange       :: Range
      -- ^ Range of checked argument, where present.
      --   E.g. inserted implicits have no correponding abstract syntax.
  , caConstraint  :: Maybe (Abs Constraint)
      -- ^ Head constraint before applying the argument.
  }
  deriving Show

data ArgsCheckState a = ACState
  { acCheckedArgs :: [CheckedArg]
      -- ^ Checked and inserted arguments so far.
  , acFun         :: A.Expr
      -- ^ The function applied to the already checked arguments.
  , acType        :: Type
      -- ^ Type of the function (for checking the remaining arguments).
  , acData        :: a
  }
  deriving Show

----------------------------------------------------------------------------------------------------
-- * Type checking warnings (aka non-fatal errors)
----------------------------------------------------------------------------------------------------

-- | A non-fatal error is an error which does not prevent us from
-- checking the document further and interacting with the user.

data Warning
  = NicifierIssue            DeclarationWarning
  | TerminationIssue         (List1 TerminationError)
  | UnreachableClauses       QName (List1 Range)
  -- ^ @UnreachableClauses f rs@ means that the clauses in @f@ whose ranges are @rs@
  --   are unreachable.
  | CoverageIssue            QName (List1 (Telescope, [NamedArg DeBruijnPattern]))
  -- ^ `CoverageIssue f pss` means that `pss` are not covered in `f`
  | CoverageNoExactSplit     QName (List1 Clause)
  | InlineNoExactSplit       QName Clause
    -- ^ 'Clause' was turned into copattern matching clause(s) by an @{-# INLINE constructor #-}@
    --   and thus is not a definitional equality any more.
  | NotStrictlyPositive      QName (Seq W.OccursWhere)
  | ConstructorDoesNotFitInData DataOrRecord_ QName Sort Sort TCErr
      -- ^ Checking whether constructor 'QName' 'Sort' fits into @data@ 'Sort'
      --   produced 'TCErr'.
  | CoinductiveEtaRecord QName
      -- ^ A record type declared as both @coinductive@ and having @eta-equality@.
  | UnguardedEtaRecordW QName
      -- ^ A record type with @eta-equality@ which unguarded.
      --   This warning can be switched off via the @ETA_EQUALITY@ pragma.

  | UnsolvedMetaVariables    (Set1 Range)  -- ^ Do not use directly with 'warning'
  | UnsolvedInteractionMetas (Set1 Range)  -- ^ Do not use directly with 'warning'
  | UnsolvedConstraints      (List1 ProblemConstraint)  -- no instance Ord ProblemConstraint
    -- ^ Do not use directly with 'warning'
  | InteractionMetaBoundaries (Set1 Range)
    -- ^ Do not use directly with 'warning'

  | CantGeneralizeOverSorts (Set1 MetaId)
  | AbsurdPatternRequiresAbsentRHS
  | OldBuiltin               BuiltinId BuiltinId
    -- ^ In `OldBuiltin old new`, the BUILTIN old has been replaced by new.
  | BuiltinDeclaresIdentifier BuiltinId
    -- ^ The builtin declares a new identifier, so it should not be in scope.
  | DuplicateRecordDirective C.RecordDirective
    -- ^ The given record directive is conflicting with a prior one in the same record declaration.
  | EmptyRewritePragma
    -- ^ If the user wrote just @{-\# REWRITE \#-}@.
  | EmptyWhere
    -- ^ An empty @where@ block is dead code.
  -- TODO: linearity
  -- -- | FixingQuantity String Quantity Quantity
  -- --   -- ^ Auto-correcting quantity pertaining to 'String' /from/ /to/.
  | FixingRelevance String Relevance Relevance
    -- ^ Auto-correcting relevance pertaining to 'String' /from/ /to/.
  | FixingCohesion String Cohesion Cohesion
    -- ^ Auto-correcting cohesion pertaining to 'String' /from/ /to/.
  | FixingPolarity String PolarityModality PolarityModality
    -- ^ Auto-correcting polarity pertaining to 'String' /from/ /to/.
  | IgnoringRew String RewriteAnn
    -- ^ Auto-correcting rewrite pertaining to 'String' by ignoring it
  | IllformedAsClause String
    -- ^ If the user wrote something other than an unqualified name
    --   in the @as@ clause of an @import@ statement.
    --   The 'String' gives optionally extra explanation.
  | InvalidCharacterLiteral Char
    -- ^ A character literal Agda does not support, e.g. surrogate code points.
  | ClashesViaRenaming NameOrModule (Set1 C.Name)
    -- ^ If a `renaming' import directive introduces a name or module name clash
    --   in the exported names of a module.
    --   (See issue #4154.)
  | UnusedImports A.ModuleName (Maybe (List1 C.ImportedName))
    -- ^ The given module was opened but the names and modules in the list were not used.
    --   They are given as they are in scope after the opening,
    --   with the ranges from the opening directive (if any).
    --   If 'Nothing', then none of the imported names and modules was used.
  | UselessPatternDeclarationForRecord String
    -- ^ The 'pattern' declaration is useless in the presence
    --   of either @coinductive@ or @eta-equality@.
    --   Content of 'String' is "coinductive" or "eta", resp.
  | UselessPragma Range Doc
    -- ^ Warning when pragma is useless and thus ignored.
    --   'Range' is for dead code highlighting.
  | UselessPublic UselessPublicReason
    -- ^ If the user opens a module public before the module header.
    --   (See issue #2377.)
  | UselessHiding (List1 C.ImportedName)
    -- ^ Names in `hiding` directive that don't hide anything
    --   imported by a `using` directive.
  | UselessInline            QName
  | UselessTactic
    -- ^ A tactic attribute applied to a non-hidden (visible or instance) argument.
  | WrongInstanceDeclaration KwRange
    -- ^ The 'KwRange' is the range of the @instance@ keyword.
  | InstanceWithExplicitArg  KwRange QName
    -- ^ An instance was declared with an implicit argument, which means it
    --   will never actually be considered by instance search.
    --   The 'KwRange' is the range of the @instance@ keyword.
  | InstanceNoOutputTypeName Doc
  -- ^ The type of an instance argument doesn't end in a named or
  -- variable type, so it will never be considered by instance search.
  | InstanceArgWithExplicitArg Doc
  -- ^ As InstanceWithExplicitArg, but for local bindings rather than
  --   top-level instances.
  | InversionDepthReached    QName
  -- ^ The --inversion-max-depth was reached.

  -- Safe flag errors
  | SafeFlagPostulate QName
  | SafeFlagPragma (Set String)
      -- ^ Unsafe OPTIONS.
  | SafeFlagWithoutKFlagPrimEraseEquality
  | WithoutKFlagPrimEraseEquality
  | ConflictingPragmaOptions String String
    -- ^ `ConflictingPragmaOptions a b`:
    --   Inconsistent options `--a` and `--no-b`, since `--a` implies `--b`. Ignoring `--no-b`.
  | OptionWarning            OptionWarning
  | ParseWarning             ParseWarning
  | LibraryWarning           LibWarning
  | DeprecationWarning String (Maybe String) String
    -- ^ @DeprecationWarning old new version@:
    --   @old@ is deprecated, use @new@ instead (if given).
    --   This will be an error in @version@.
  | UserWarning Text
    -- ^ User-defined warning (e.g. to mention that a name is deprecated)
  | DuplicateUsing (List1 C.ImportedName)
    -- ^ Duplicate mentions of the same name in @using@ directive(s).
  | FixityInRenamingModule (List1 Range)
    -- ^ Fixity of modules cannot be changed via renaming (since modules have no fixity).
  | ModuleDoesntExport C.QName [C.Name] [C.Name] (List1 C.ImportedName)
    -- ^ Some imported names are not actually exported by the source module.
    --   The second argument is the names that could be exported.
    --   The third  argument is the module names that could be exported.
  | InfectiveImport Doc
    -- ^ Importing a file using an infective option into one which doesn't
  | CoInfectiveImport Doc
    -- ^ Importing a file not using a coinfective option from one which does
  | ConfluenceCheckingIncompleteBecauseOfMeta QName
    -- ^ Confluence checking incomplete because the definition of the 'QName'
    --   contains unsolved metavariables.
  | ConfluenceForCubicalNotSupported
    -- ^ Confluence checking with @--cubical@ might be incomplete.
  | NotARewriteRule C.QName IsAmbiguous
    -- ^ 'IllegalRewriteRule' detected during scope checking.
  | IllegalRewriteRule SerialisableRewriteOrigin IllegalRewriteRuleReason
  | RewriteNonConfluent Term Term Term Doc
    -- ^ Confluence checker found critical pair and equality checking
    --   resulted in a type error
  | RewriteMaybeNonConfluent Term Term [Doc]
    -- ^ Confluence checker got stuck on computing overlap between two
    --   rewrite rules
  | RewriteAmbiguousRules Term Term Term
    -- ^ The global confluence checker found a term @u@ that reduces
    --   to both @v1@ and @v2@ and there is no rule to resolve the
    --   ambiguity.
  | RewriteMissingRule Term Term Term
    -- ^ The global confluence checker found a term @u@ that reduces
    --   to @v@, but @v@ does not reduce to @rho(u)@.
  | InferredLocalRewrite MetaId Term
    -- ^ Inferred that some meta should be solved with an @rewrite function
    --   (We never infer local rewrite rules)
  | SmartWithIdiom Name
    -- ^ Inspect idiom ("with ... in ..." syntax) used with --smart-with
    --   enabled
  | PragmaCompileDefined QName
    -- ^ @COMPILE@ pragma for a defined symbol.
  | PragmaCompileErased BackendName QName
    -- ^ COMPILE directive for an erased symbol.
  | PragmaCompileList
    -- ^ @COMPILE GHC@ pragma for lists; ignored.
  | PragmaCompileMaybe
    -- ^ @COMPILE GHC@ pragma for @MAYBE@; ignored.
  | PragmaCompileUnparsable String
    -- ^ @COMPILE GHC@ pragma 'String' not parsable; ignored.
  | PragmaCompileWrong QName String
    -- ^ Wrong @COMPILE GHC@ given for 'QName'; explanation is in 'String'.
  | PragmaCompileWrongName C.QName IsAmbiguous
    -- ^ @COMPILE@ pragma with name 'C.QName' that is not an unambiguous constructor or definition.
  | PragmaExpectsDefinedSymbol String C.QName
    -- ^ Pragma 'String' with name 'C.QName' that is not an 'A.Def'.
  | PragmaExpectsUnambiguousConstructorOrFunction String C.QName IsAmbiguous
    -- ^ Pragma 'String' with name 'C.QName' that is not an unambiguous constructor or definition.
    --   General form of 'PragmaCompileWrongName' and 'NotARewriteRule'.
  | PragmaExpectsUnambiguousProjectionOrFunction String C.QName IsAmbiguous
    -- ^ Pragma 'String' with name 'C.QName' that is not an unambiguous projection or function.
  | UnknownJSPrimitive String
    -- ^ A primitive was compiled to @Undefined@ by the JS backend
    --   because it was not listed in the known or intentionally
    --   undefined primitives.
  | NoMain TopLevelModuleName
    -- ^ Compiler run on module that does not have a @main@ function.
  | NotInScopeW C.QName
    -- ^ Out of scope error we can recover from.
  | UnsupportedIndexedMatch Doc
    -- ^ Was not able to compute a full equivalence when splitting.
  | AsPatternShadowsConstructorOrPatternSynonym ConstructorOrPatternSynonym
    -- ^ The as-name in an as-pattern may not shadow a constructor
    --   or pattern synonym name,
    --   because this can be confusing to read.
  | PatternShadowsConstructor C.Name A.QName
    -- ^ A pattern variable has the name of a constructor
    --   (data constructor or matchable record constructor).
  | PlentyInHardCompileTimeMode QωOrigin
    -- ^ Explicit use of @@ω@ or @@plenty@ in hard compile-time mode.
  | RecordFieldWarning RecordFieldWarning

  -- Opaque
  | MissingTypeSignatureForOpaque QName IsOpaque
    -- ^ An @abstract@ or @opaque@ definition lacks a type signature.
  | NotAffectedByOpaque
  | UnfoldingWrongName C.QName
      -- ^ Name in @unfolding@ clause does not resolve to unambiguous defined name.
  | UnfoldTransparentName QName
  | UselessOpaque

  -- Recoverable scope-checking errors
  | HiddenNotInArgumentPosition C.Expr
  | InstanceNotInArgumentPosition C.Expr
  | MacroInLetBindings
  | AbstractInLetBindings
  | IllegalDeclarationInDataDefinition (List1 C.Declaration)
      -- ^ The declaration list comes from a single 'C.NiceDeclaration'.

  -- Display form warnings
  | InvalidDisplayForm QName String
      -- ^ DISPLAY form for 'QName' is invalid because 'String'.
  | UnusedVariablesInDisplayForm (List1 A.Name)
      -- ^ The given names are bound in the lhs of the display form
      --   but not used on the rhs.
      --   This can indicate a user misunderstanding of display forms.

  -- Type checker warnings
  | ShouldBeEtaRecordPattern
      -- ^ Irrefutable match (match in binder) on a non-eta record pattern.
      --   Some expected definitional equalities will not hold.
  | TooManyArgumentsToSort QName (List1 (NamedArg A.Expr))
      -- ^ Extra arguments to sort (will be ignored).
  | DefinitionBeforeDeclaration A.AbstractName
      -- ^ A definition appears before its declaration in a @mutual@ block.
  | RewritesNothing
      -- ^ A @rewrite@ expression that does not fire.
  | WithClauseProjectionFixityMismatch
    { withClausePattern          :: NamedArg A.Pattern
    , withClauseProjectionOrigin :: ProjOrigin
    , parentPattern              :: NamedArg DeBruijnPattern
    , parentProjectionOrigin     :: ProjOrigin
    }
    -- ^ The with-clause uses projection in a different fixity style
    --   than the parent clause.
  | RecursiveRecordNeedsInductivity QName
      -- ^ A record type inferred as recursive needs a manual declaration
      --   whether it should be inductively or coinductively.

  -- Polarity warnings
  | TooManyPolarities QName PragmaPolarities
    -- ^ Too many polarities given in POLARITY pragma for 'QName'.
    --   'PragmaPolarities' contains the (likely) excessive polarities.
  | TopLevelPolarity QName PolarityModality
    -- ^ Definition with non-default polarity annotation.

  -- Cubical
  | FaceConstraintCannotBeHidden ArgInfo
    -- ^ Face constraint patterns @(i = 0)@ must be visible arguments.
  | FaceConstraintCannotBeNamed NamedName
    -- ^ Face constraint patterns @(i = 0)@ must be unnamed arguments.

  -- Not source code related
  | CustomBackendWarning String Doc
    -- ^ Used for backend-specific warnings. The string is the backend name.
  deriving (Show, Generic)

recordFieldWarningToError :: RecordFieldWarning -> TypeError
recordFieldWarningToError = \case
  W.DuplicateFields    xrs -> DuplicateFields    $ fmap fst xrs
  W.TooManyFields q ys xrs -> TooManyFields q ys $ fmap fst xrs

warningName :: Warning -> WarningName
warningName = \case
  -- special cases
  NicifierIssue dw             -> declarationWarningName dw
  OptionWarning ow             -> optionWarningName ow
  ParseWarning pw              -> parseWarningName pw
  LibraryWarning lw            -> libraryWarningName lw
  -- scope- and type-checking errors
  AsPatternShadowsConstructorOrPatternSynonym{} -> AsPatternShadowsConstructorOrPatternSynonym_
  PatternShadowsConstructor{}  -> PatternShadowsConstructor_
  AbsurdPatternRequiresAbsentRHS{} -> AbsurdPatternRequiresAbsentRHS_
  CantGeneralizeOverSorts{}    -> CantGeneralizeOverSorts_
  CoverageIssue{}              -> CoverageIssue_
  CoverageNoExactSplit{}       -> CoverageNoExactSplit_
  InlineNoExactSplit{}         -> InlineNoExactSplit_
  DeprecationWarning{}         -> DeprecationWarning_
  DuplicateRecordDirective{}   -> DuplicateRecordDirective_
  EmptyRewritePragma           -> EmptyRewritePragma_
  EmptyWhere                   -> EmptyWhere_
  -- TODO: linearity
  -- FixingQuantity{}             -> FixingQuantity_
  FixingRelevance{}            -> FixingRelevance_
  FixingCohesion{}             -> FixingCohesion_
  FixingPolarity{}             -> FixingPolarity_
  IgnoringRew{}                -> MisplacedRewrite_
  IllformedAsClause{}          -> IllformedAsClause_
  WrongInstanceDeclaration{}   -> WrongInstanceDeclaration_
  InstanceWithExplicitArg{}    -> InstanceWithExplicitArg_
  InstanceNoOutputTypeName{}   -> InstanceNoOutputTypeName_
  InstanceArgWithExplicitArg{} -> InstanceArgWithExplicitArg_
  DuplicateUsing{}             -> DuplicateUsing_
  FixityInRenamingModule{}     -> FixityInRenamingModule_
  InvalidCharacterLiteral{}    -> InvalidCharacterLiteral_
  UnusedImports{}              -> UnusedImports_
  UselessPragma{}              -> UselessPragma_
  InversionDepthReached{}      -> InversionDepthReached_
  InteractionMetaBoundaries{}  -> InteractionMetaBoundaries_
  ModuleDoesntExport{}         -> ModuleDoesntExport_
  NotInScopeW{}                -> NotInScope_
  NotStrictlyPositive{}        -> NotStrictlyPositive_
  ConstructorDoesNotFitInData{}-> ConstructorDoesNotFitInData_
  CoinductiveEtaRecord{}       -> CoinductiveEtaRecord_
  UnguardedEtaRecordW{}        -> UnguardedEtaRecordW_
  UnsupportedIndexedMatch{}    -> UnsupportedIndexedMatch_
  OldBuiltin{}                 -> OldBuiltin_
  BuiltinDeclaresIdentifier{}  -> BuiltinDeclaresIdentifier_
  SafeFlagPostulate{}          -> SafeFlagPostulate_
  SafeFlagPragma{}             -> SafeFlagPragma_
  SafeFlagWithoutKFlagPrimEraseEquality -> SafeFlagWithoutKFlagPrimEraseEquality_
  ConflictingPragmaOptions{}   -> ConflictingPragmaOptions_
  WithoutKFlagPrimEraseEquality -> WithoutKFlagPrimEraseEquality_
  TerminationIssue{}           -> TerminationIssue_
  UnreachableClauses{}         -> UnreachableClauses_
  UnsolvedInteractionMetas{}   -> UnsolvedInteractionMetas_
  UnsolvedConstraints{}        -> UnsolvedConstraints_
  UnsolvedMetaVariables{}      -> UnsolvedMetaVariables_
  UselessHiding{}              -> UselessHiding_
  UselessInline{}              -> UselessInline_
  UselessPublic{}              -> UselessPublic_
  UselessPatternDeclarationForRecord{} -> UselessPatternDeclarationForRecord_
  UselessTactic{}              -> UselessTactic_
  ClashesViaRenaming{}         -> ClashesViaRenaming_
  UserWarning{}                -> UserWarning_
  InfectiveImport{}            -> InfectiveImport_
  CoInfectiveImport{}          -> CoInfectiveImport_
  ConfluenceCheckingIncompleteBecauseOfMeta{} -> ConfluenceCheckingIncompleteBecauseOfMeta_
  ConfluenceForCubicalNotSupported{}          -> ConfluenceForCubicalNotSupported_
  IllegalRewriteRule _ reason  -> illegalRewriteWarningName reason
  NotARewriteRule{}            -> NotARewriteRule_
  RewriteNonConfluent{}        -> RewriteNonConfluent_
  RewriteMaybeNonConfluent{}   -> RewriteMaybeNonConfluent_
  RewriteAmbiguousRules{}      -> RewriteAmbiguousRules_
  RewriteMissingRule{}         -> RewriteMissingRule_
  InferredLocalRewrite{}       -> InferredLocalRewrite_
  SmartWithIdiom{}             -> SmartWithIdiom_
  PragmaCompileErased{}        -> PragmaCompileErased_
  PragmaCompileList{}          -> PragmaCompileList_
  PragmaCompileMaybe{}         -> PragmaCompileMaybe_
  PragmaCompileUnparsable{}    -> PragmaCompileUnparsable_
  PragmaCompileWrong{}         -> PragmaCompileWrong_
  PragmaCompileWrongName{}     -> PragmaCompileWrongName_
  PragmaCompileDefined{}       -> PragmaCompileDefined_
  PragmaExpectsDefinedSymbol{} -> PragmaExpectsDefinedSymbol_
  PragmaExpectsUnambiguousConstructorOrFunction{} ->
    PragmaExpectsUnambiguousConstructorOrFunction_
  PragmaExpectsUnambiguousProjectionOrFunction{} ->
    PragmaExpectsUnambiguousProjectionOrFunction_
  UnknownJSPrimitive{}         -> UnknownJSPrimitive_
  NoMain{}                     -> NoMain_
  PlentyInHardCompileTimeMode{}
                               -> PlentyInHardCompileTimeMode_
  -- record field warnings
  RecordFieldWarning w -> case w of
    W.DuplicateFields{}   -> DuplicateFields_
    W.TooManyFields{}     -> TooManyFields_

  -- opaque warnings
  MissingTypeSignatureForOpaque{} -> MissingTypeSignatureForOpaque_
  NotAffectedByOpaque{}   -> NotAffectedByOpaque_
  UselessOpaque{}         -> UselessOpaque_
  UnfoldingWrongName{}    -> UnfoldingWrongName_
  UnfoldTransparentName{} -> UnfoldTransparentName_

  -- Recoverable scope-checking errors
  HiddenNotInArgumentPosition{}   -> HiddenNotInArgumentPosition_
  InstanceNotInArgumentPosition{} -> InstanceNotInArgumentPosition_
  MacroInLetBindings{}            -> MacroInLetBindings_
  AbstractInLetBindings{}         -> AbstractInLetBindings_
  IllegalDeclarationInDataDefinition{} -> IllegalDeclarationInDataDefinition_

  -- Display forms
  InvalidDisplayForm{}                 -> InvalidDisplayForm_
  UnusedVariablesInDisplayForm{}       -> UnusedVariablesInDisplayForm_

  -- Type checking
  ShouldBeEtaRecordPattern{}           -> ShouldBeEtaRecordPattern_
  TooManyArgumentsToSort{}             -> TooManyArgumentsToSort_
  DefinitionBeforeDeclaration{}        -> DefinitionBeforeDeclaration_
  RecursiveRecordNeedsInductivity{}    -> RecursiveRecordNeedsInductivity_
  RewritesNothing{}                    -> RewritesNothing_
  WithClauseProjectionFixityMismatch{} -> WithClauseProjectionFixityMismatch_

  -- Polarities
  TooManyPolarities{}                  -> TooManyPolarities_
  TopLevelPolarity{}                   -> TopLevelPolarity_

  -- Cubical
  FaceConstraintCannotBeHidden{} -> FaceConstraintCannotBeHidden_
  FaceConstraintCannotBeNamed{}  -> FaceConstraintCannotBeNamed_

  -- Backend warnings
  CustomBackendWarning{} -> CustomBackendWarning_

illegalRewriteWarningName :: IllegalRewriteRuleReason -> WarningName
illegalRewriteWarningName = \case
  LHSNotDefinitionOrConstructor{}      -> RewriteLHSNotDefinitionOrConstructor_
  VariablesNotBoundByLHS{}             -> RewriteVariablesNotBoundByLHS_
  VariablesBoundMoreThanOnce{}         -> RewriteVariablesBoundMoreThanOnce_
  VariablesBoundInSingleton{}          -> RewriteVariablesBoundInSingleton_
  LHSReduces{}                         -> RewriteLHSReduces_
  HeadSymbolIsProjectionLikeFunction{} -> RewriteHeadSymbolIsProjectionLikeFunction_
  HeadSymbolIsTypeConstructor{}        -> RewriteHeadSymbolIsTypeConstructor_
  HeadSymbolContainsMetas{}            -> RewriteHeadSymbolContainsMetas_
  ConstructorParametersNotGeneral{}    -> RewriteConstructorParametersNotGeneral_
  ContainsUnsolvedMetaVariables{}      -> RewriteContainsUnsolvedMetaVariables_
  BlockedOnProblems{}                  -> RewriteBlockedOnProblems_
  RequiresDefinitions{}                -> RewriteRequiresDefinitions_
  DoesNotTargetRewriteRelation         -> RewriteDoesNotTargetRewriteRelation_
  BeforeFunctionDefinition             -> RewriteBeforeFunctionDefinition_
  BeforeMutualFunctionDefinition{}     -> RewriteBeforeMutualFunctionDefinition_
  DuplicateRewriteRule                 -> DuplicateRewriteRule_
  LocalRewriteOutsideTelescope         -> LocalRewriteOutsideTelescope_
  IntervalVariablesPresent{}           -> RewriteContainsIntervalVariables_
  -- These reasons (associated with --smart-with rewrite rules) are always hard
  -- errors
  LHSNotNeutral{}                      -> __IMPOSSIBLE__
  SmartWithOccursFail{}                -> __IMPOSSIBLE__
  RHSContainsClosures{}                -> __IMPOSSIBLE__

-- | Should warnings of that type be serialized?
--
-- Only when changes in the source code can silence or influence the warning.
--
isSourceCodeWarning :: WarningName -> Bool
isSourceCodeWarning = \case
  WarningProblem_ -> False
  _ -> True

data TCWarning
  = TCWarning
    { tcWarningLocation :: CallStack
        -- ^ Location in the internal Agda source code location where the error raised
    , tcWarningRange    :: Range
        -- ^ Range where the warning was raised
    , tcWarning         :: Warning
        -- ^ The warning itself
    , tcWarningDoc      :: Doc -- DocTree
        -- ^ The warning printed in the state and environment where it was raised
    , tcWarningString   :: String
        -- ^ Caches @render tcWarningDoc@ for the sake of an 'Ord' instance.
    , tcWarningCached :: Bool
        -- ^ Should the warning be affected by caching.
    }
  deriving (Show, Generic)

tcWarningOrigin :: TCWarning -> SrcFile
tcWarningOrigin = rangeFile . tcWarningRange

instance HasRange TCWarning where
  getRange = tcWarningRange

instance Eq TCWarning where
  (==) = (==) `on` tcWarningRange &&& tcWarningString

instance Ord TCWarning where
  compare = compare `on` tcWarningRange &&& tcWarningString

----------------------------------------------------------------------------------------------------
-- * Type checking errors
----------------------------------------------------------------------------------------------------

-- | Information about a call.

data CallInfo = CallInfo
  { callInfoTarget :: QName
    -- ^ Target function name.  (Contains its range.)
  , callInfoCall :: Closure Term
    -- ^ To be formatted representation of the call.
  } deriving (Show, Generic)
    -- no Eq, Ord instances: too expensive! (see issues 851, 852)

instance HasRange CallInfo where
  getRange = getRange . callInfoTarget

-- | We only 'show' the name of the callee.
instance Pretty CallInfo where pretty = pretty . callInfoTarget

-- | Information about a mutual block which did not pass the
-- termination checker.

data TerminationError = TerminationError
  { termErrFunctions :: [QName]
    -- ^ The functions which failed to check. (May not include
    -- automatically generated functions.)
  , termErrCalls :: [CallInfo]
    -- ^ The problematic call sites.
  , termErrGuardednessHelps :: GuardednessHelps
    -- ^ Is the termination error resolved by activating @--guardedness@?
  } deriving (Show, Generic)

-- | Error when splitting a pattern variable into possible constructor patterns.
data SplitError
  = NotADatatype        (Closure Type)  -- ^ Neither data type nor record.
  | BlockedType Blocker (Closure Type)  -- ^ Type could not be sufficiently reduced.
  | ErasedDatatype ErasedDatatypeReason (Closure Type)
                                        -- ^ Data type, but in erased position.
  | CoinductiveDatatype (Closure Type)  -- ^ Split on codata not allowed.
  -- UNUSED, but keep!
  -- -- | NoRecordConstructor Type  -- ^ record type, but no constructor
  | UnificationStuck
    { cantSplitBlocker  :: Maybe Blocker -- ^ Blocking metavariable (if any)
    , cantSplitConName  :: QName        -- ^ Constructor.
    , cantSplitTel      :: Telescope    -- ^ Context for indices.
    , cantSplitConIdx   :: Args         -- ^ Inferred indices (from type of constructor).
    , cantSplitGivenIdx :: Args         -- ^ Expected indices (from checking pattern).
    , cantSplitFailures :: [UnificationFailure] -- ^ Reason(s) why unification got stuck.
    }
  | CosplitNoTarget
      -- ^ We do not know the target type of the clause.
  | CosplitNoRecordType (Closure Type)
      -- ^ Target type is not a record type.
  | CannotCreateMissingClause QName (Telescope,[NamedArg DeBruijnPattern]) Doc (Closure (Abs Type))

  | GenericSplitError String
  deriving (Show, Generic)

data NegativeUnification
  = UnifyConflict Telescope Term Term
  | UnifyCycle Telescope Int Term
  deriving (Show, Generic)

data UnificationFailure
  = UnifyIndicesNotVars Telescope Type Term Term Args -- ^ Failed to apply injectivity to constructor of indexed datatype
  | UnifyRecursiveEq Telescope Type Int Term          -- ^ Can't solve equation because variable occurs in (type of) lhs
  | UnifyReflexiveEq Telescope Type Term              -- ^ Can't solve reflexive equation because --without-K is enabled
  | UnifyUnusableModality Telescope Type Int Term Modality  -- ^ Can't solve equation because solution modality is less "usable"
  | UnifyVarInRewrite Telescope Type Int Term         -- ^ Can't solve equation because variable occurs in a local rewrite rule
  | UnifyVarInRewriteEta Telescope Int                -- ^ Can't eta-expand variable because variable occurs in a local rewrite rule
  deriving (Show, Generic)

data UnquoteError
  = BlockedOnMeta TCState Blocker
  | CannotDeclareHiddenFunction QName
      -- ^ Attempt to @unquoteDecl@ with 'Hiding' other than 'NotHidden'.
  | CommitAfterDef
  | ConInsteadOfDef QName String String
  | DefineDataNotData QName
  | DefInsteadOfCon QName String String
  | EscapingVariable (Closure Term)
      -- ^ Given meta-program produces unbound variable under @extendContext@.
  | MissingDeclaration QName
  | MissingDefinition (List1 QName)
      -- ^ These names should have been defined by the meta-program, but were not.
  | NakedUnquote
  | NonCanonical String I.Term
  | PatLamWithoutClauses I.Term
  | StaleMeta TopLevelModuleName MetaId
      -- ^ Attempt to unquote a serialized meta.
  | TooManyParameters Nat A.Expr
      -- ^ Attempt to shave of 'Nat' many parameters from function type 'A.Expr'.
  | UnboundName QName
  deriving (Show, Generic)

-- | Error when trying to call an external executable during reflection.
data ExecError
  = ExeNotTrusted ExeName ExeMap
      -- ^ The given executable is not listed as trusted.
  | ExeNotFound ExeName FilePath
      -- ^ The given executable could not be found under the given path.
  | ExeNotExecutable ExeName FilePath
      -- ^ The given file path does not have executable permissions.
  deriving (Show, Generic)

data TypeError
        = InternalError String
        | NotImplemented String
        | NotSupported String
        | CompilationError String
        | SyntaxError String
             -- ^ Essential syntax error thrown after successful parsing.
             --   Description in 'String'.
        | OptionError OptionError
             -- ^ Error thrown by the option parser.
        | NicifierError DeclarationException'
             -- ^ Error thrown in the nicifier phase 'Agda.Syntax.Concrete.Definitions'.
        | DoNotationError String
             -- ^ Error during unsugaring some @do@ notation.
             --   Error message in 'String'.
        | IdiomBracketError String
             -- ^ Error during (operator) parsing and interpreting the contents of idiom brackets.
             --   Error message in 'String'.
        | NoKnownRecordWithSuchFields [C.Name]
            -- ^ The user has given a record expression with the given fields,
            --   but no record type known to type inference has all these fields.
            --   The list can be empty.
        | ShouldEndInApplicationOfTheDatatype Type
            -- ^ The target of a constructor isn't an application of its
            -- datatype. The 'Type' records what it does target.
        | ConstructorPatternInWrongDatatype
             QName          -- ^ Name of the constructor.
             QName          -- ^ Name of the data or record type.
             DataOrRecord_  -- ^ Whether it is a data or a record type.
        | CantResolveOverloadedConstructorsTargetingSameDatatype QName (List1 QName)
          -- ^ Datatype, constructors.
        | ConstructorDoesNotTargetGivenType QName Type -- ^ constructor, type
        | InvalidDottedExpression
            -- ^ @.e@ in non-argument position.
        | LiteralTooBig
            -- ^ An integer literal that would be too costly to expand to unary.
        | NegativeLiteralInPattern
            -- ^ Negative literals are not supported in patterns.
        | WrongHidingInLHS
            -- ^ The left hand side of a function definition has a hidden argument
            --   where a non-hidden was expected.
        | WrongHidingInLambda Type
            -- ^ Expected a non-hidden function and found a hidden lambda.
        | WrongHidingInApplication Type
            -- ^ A function is applied to a hidden argument where a non-hidden was expected.
        | WrongHidingInProjection QName
        | IllegalHidingInPostfixProjection (NamedArg C.Expr)
        | WrongNamedArgument (NamedArg A.Expr) (List1 NamedName)
            -- ^ A function is applied to a hidden\/instance named argument it does not have.
            -- The list contains names of possible hidden\/instance arguments at this point.
        | WrongNamedArgumentInLHS Hiding ArgName [ArgName]
            -- ^ A left hand side (or lambda) has a hidden\/instance named argument
            --   that the function type does not have.
            --   The list contains names of possible hidden\/instance arguments at this point.
        | WrongAnnotationInLambda
            -- ^ Wrong user-given (lock/tick) annotation in lambda.
        | WrongIrrelevanceInLambda
            -- ^ Wrong user-given relevance annotation in lambda.
        | WrongQuantityInLambda
            -- ^ Wrong user-given quantity annotation in lambda.
        | WrongCohesionInLambda
            -- ^ Wrong user-given cohesion annotation in lambda.
        | WrongPolarityInLambda
            -- ^ Wrong user-given polarity annotation in lambda.
        | QuantityMismatch Quantity Quantity
            -- ^ The given quantity does not correspond to the expected quantity.
        | HidingMismatch Hiding Hiding
            -- ^ The given hiding does not correspond to the expected hiding.
        | RelevanceMismatch Relevance Relevance
            -- ^ The given relevance does not correspond to the expected relevance.
        | ForcedConstructorNotInstantiated A.Pattern
        | IllformedProjectionPatternAbstract A.Pattern
        | IllformedProjectionPatternConcrete C.Pattern
        | CannotEliminateWithPattern
            (Maybe Blocker)        -- ^ Blocker of the type.
            (NamedArg A.Pattern)   -- ^ 'isProjP' fails for this, but it could be a hidden 'ProjP'.
            Type                   -- ^ Type to be eliminated.
        | CannotEliminateWithProjection (Maybe Blocker) (Arg Type) Bool QName
        | WrongNumberOfConstructorArguments QName Nat Nat
        | ShouldBeEmpty Type [DeBruijnPattern]
            -- ^ Type should be empty. The list gives possible patterns that match, but can be empty.
        | ShouldBeASort Type
            -- ^ The given type should have been a sort.
        | ShouldBePi Type
            -- ^ The given type should have been a pi.
        | ShouldBePath Type
        | ShouldBeRecordType Type
        | ShouldBeRecordPattern
        | EtaPragmaVsNoEtaEquality
            -- ^ A record has been declared as both @ETA_EQUALITY@ and @no-eta-equality@.
        | CannotApply A.Expr Type
            -- ^ The given expression is used as a function
            --   but its type is not a function type.
        | InvalidTypeSort Sort
            -- ^ This sort is not a type expression.
        | SplitOnCoinductive
        | SplitOnIrrelevant (Dom Type)
        | SplitOnUnusableCohesion (Dom Type)
        | SplitOnUnusablePolarity (Dom Type)
        -- UNUSED: -- | SplitOnErased (Dom Type)
        | SplitOnNonVariable Term Type
        | SplitOnNonEtaRecord QName
        | SplitOnAbstract QName
        | SplitOnUnchecked QName
        | SplitOnPartial (Dom Type)
        | SplitInProp DataOrRecordE
        | DefinitionIsIrrelevant QName
        | DefinitionIsErased QName
        | ProjectionIsIrrelevant QName
        | VariableIsIrrelevant Name
        | VariableIsErased Name
        | VariableIsOfUnusableCohesion Name Cohesion
        | LambdaIsErased
        | RecordIsErased
        | InvalidModalTelescopeUse Term Modality Modality Definition
        | VariableIsOfUnusablePolarity Name PolarityModality
        | ConversionError_ ConversionError
        | NotLeqSort Sort Sort
        | MetaCannotDependOn MetaId Term Nat
            -- ^ The arguments are the meta variable, the proposed solution,
            --   and the parameter that it wants to depend on.
        | MetaIrrelevantSolution MetaId Term
            -- ^ When solving @'MetaId' ... := 'Term'@,
            --   part of the 'Term' is invalid as it was created in an irrelevant context.
        | MetaErasedSolution MetaId Term
            -- ^ When solving @'MetaId' ... := 'Term'@,
            --   part of the 'Term' is invalid as it was created in an erased context.
        | UserError Doc
            -- ^ Error message produced by a meta program.
        | SortOfSplitVarError (Maybe Blocker) Doc
          -- ^ the meta is what we might be blocked on.
        | WrongSharpArity A.QName
        | BuiltinMustBeConstructor BuiltinId A.Expr
        | BuiltinMustBeData BuiltinId Int
        | BuiltinMustBeDef BuiltinId
        | BuiltinMustBeFunction BuiltinId
        | BuiltinMustBePostulate BuiltinId
        | NoSuchBuiltinName String
        | InvalidBuiltin String
        | DuplicateBuiltinBinding BuiltinId Term Term
        | NoBindingForBuiltin BuiltinId
        | NoBindingForPrimitive PrimitiveId
        | NoSuchPrimitiveFunction String
        | DuplicatePrimitiveBinding PrimitiveId QName QName
        | WrongArgInfoForPrimitive PrimitiveId ArgInfo ArgInfo
        | TrustedBuiltin BuiltinId
        | TrustedPrimitive QName
        | ShadowedModule C.Name (List1 A.ModuleName)
        | BuiltinInParameterisedModule BuiltinId
        | IllegalLetInTelescope C.TypedBinding
        | IllegalPatternInTelescope C.Binder
        | AbsentRHSRequiresAbsurdPattern
        | TooManyFields QName [C.Name] (List1 C.Name)
          -- ^ Record type, fields not supplied by user, possibly non-fields but supplied.
        | DuplicateFields (List1 C.Name)
        | DuplicateConstructors (List1 C.Name)
        | DuplicateOverlapPragma QName OverlapMode OverlapMode
        | WithOnFreeVariable A.Expr Term
        | UnexpectedWithPatterns (List1 A.Pattern)
        | WithClausePatternMismatch A.Pattern (NamedArg DeBruijnPattern)
        | IllTypedPatternAfterWithAbstraction A.Pattern
        | TooFewPatternsInWithClause
        | TooManyPatternsInWithClause
        | PathAbstractionFailed (Abs Type)
        | FieldOutsideRecord
        | ModuleArityMismatch A.ModuleName Telescope (Either (List1 (NamedArg A.Expr)) Args)
        | GeneralizeCyclicDependency
        | ReferencesFutureVariables Term (List1 Int) (Arg Term) Int
          -- ^ The first term references the given list of variables,
          -- which are in "the future" with respect to the given lock
          -- (and its leftmost variable)
        | DoesNotMentionTicks Term Type (Arg Term)
          -- ^ Arguments: later term, its type, lock term. The lock term
          -- does not mention any @lock variables.
        | MismatchedProjectionsError QName QName
        | AttributeKindNotEnabled String String String
        | InvalidProjectionParameter (NamedArg A.Expr)
        | TacticAttributeNotAllowed
        | CannotRewriteByNonEquation Type
        | MacroResultTypeMismatch Type
        | NamedWhereModuleInRefinedContext [Term] [String]
            -- ^ The lists should have the same length.
            --   TODO: enforce this by construction.
        | NamedWhereModuleUnderWith
            -- ^ A named @where@ module in a @with@ or @rewrite@ clause.
            --   Disallowed since Agda 2.9.0, see issue #8698.
        | ComatchingDisabledForRecord QName
    -- Rewriting errors
        | IlltypedRewriteRule Doc
            -- TODO: split this into finer errors rather than using 'Doc',
            -- and add reproducers for all the shades of this error to the testsuite.
            -- ^ When constructing a rewrite rule from a type,
            --   an error occurred, possibly due to non-confluence of rewrite rules.
            --   This was a @GenericDocError@ before.
        | IncorrectTypeForRewriteRelation QName IncorrectTypeForRewriteRelationReason
        | IllegalSmartWithRewriteRule LocalRewriteInfo IllegalRewriteRuleReason
        -- ^ TODO: Better error messages
    -- Cubical errors
        | CannotGenerateHCompClause Type
            -- ^ Cannot generate @hcomp@ clause because type is not fibrant.
        | CannotGenerateTransportClause QName (Closure (Abs Type))
            -- ^ Cannot generate transport clause because type is not fibrant.
        | CubicalNotErasure QName
            -- ^ Name was defined for @--cubical[=full]@
            --   and for use in @--cubical=erased@ the option @--erasure@ is needed.
        | CubicalPrimitiveNotFullyApplied QName
        | ExpectedIntervalLiteral A.Expr
            -- ^ Expected an interval literal (0 or 1) but found 'A.Expr'.
        | FaceConstraintDisjunction
        | FaceConstraintUnsatisfiable
        | PatternInPathLambda
            -- ^ Attempt to pattern match in an abstraction of interval type.
        | PatternInSystem
            -- ^ Attempt to pattern or copattern match in a system.
        | CannotGenerateTransportLocalRewrite QName
            -- ^ Cannot generate transport for data or record type because there
            --   is a local rewrite rule in the telescope.
    -- Data errors
        | UnexpectedParameter A.LamBinding
        | NoParameterOfName ArgName [ArgName]
        | UnexpectedModalityAnnotationInParameter A.LamBinding
        | ExpectedBindingForParameter (Dom Type) (Abs Type)
        | UnexpectedTypeSignatureForParameter (List1 (NamedArg A.Binder))
        | SortDoesNotAdmitDataDefinitions QName Sort
        | SortCannotDependOnItsIndex QName Type
    -- Modality errors
        | UnusableAtModality WhyCheckModality Modality Term
    -- Coverage errors
        | SplitError SplitError
        | ImpossibleConstructor QName NegativeUnification
    -- Positivity and polarity errors
        | DatatypeIndexPolarity
            -- ^ An index of a data type has a polarity different from 'Mixed'.
        | UnguardedEtaRecord QName

    -- Sized type errors
        | CannotSolveSizeConstraints (List1 (ProblemConstraint, HypSizeConstraint)) Doc
            -- ^ The list of constraints is given redundantly as pairs of
            --   'ProblemConstraint' (original constraint) and
            --   'HypSizeConstraint' (form with size assumptions in context spelled out).
            --   The 'Doc' is some extra reason for why solving failed.
        | ContradictorySizeConstraint (ProblemConstraint, HypSizeConstraint)
        | EmptyTypeOfSizes Term
            -- ^ This type, representing a type of sizes, might be empty.
        | FunctionTypeInSizeUniv Term
            -- ^ This term, a function type constructor, lives in
            --   @SizeUniv@, which is not allowed.
        | PostulatedSizeInModule
    -- Import errors
        | LibraryError LibErrors
            -- ^ Collected errors when processing the @.agda-lib@ file.
        | LibTooFarDown TopLevelModuleName AgdaLibFile
            -- ^ The @.agda-lib@ file for the given module is not on the right level.
        | SolvedButOpenHoles TopLevelModuleNameWithSourceFile
          -- ^ Some interaction points (holes) in the given module have not been filled by the user.
          --   These are not 'UnsolvedMetas' since unification solved them.
          --   This is an error, since interaction points are never filled
          --   without user interaction.
        | CyclicModuleDependency (List2 TopLevelModuleName)
            -- ^ The cycle starts and ends with the same module.
        | FileNotFound TopLevelModuleName (List1 AbsolutePath)
            -- ^ No file for the module was found when searching
            --   in the given list of include directories.
        | OverlappingProjects AbsolutePath TopLevelModuleName TopLevelModuleName
        | AmbiguousTopLevelModuleName TopLevelModuleName (List2 AbsolutePath)
            -- ^ The given module has at least 2 file locations.
        | ModuleNameUnexpected TopLevelModuleNameWithSourceFile TopLevelModuleName
          -- ^ Found module name, expected module name.
        | ModuleNameDoesntMatchFileName TopLevelModuleName (List1 AbsolutePath)
            -- ^ No matching file for the module was found when searching
            --   in the given list of include directories.
        | ModuleDefinedInOtherFile TopLevelModuleName AbsolutePath AbsolutePath
          -- ^ Module name, file from which it was loaded, file which
          -- the include path says contains the module.
        | InvalidFileName AbsolutePath InvalidFileNameReason
          -- ^ The file name does not correspond to a module name.
        | ModuleNameHashCollision RawTopLevelModuleName (Maybe RawTopLevelModuleName)
    -- Scope errors
        | BothWithAndRHS
        | AbstractConstructorNotInScope A.QName
        | CopatternHeadNotProjection C.QName
        | NotAllowedInDotPatterns NotAllowedInDotPatterns
        | NotInScope C.QName
        | NoSuchModule C.QName
        | AmbiguousName C.QName AmbiguousNameReason
        | AmbiguousModule C.QName (List1 A.ModuleName)
        | AmbiguousField C.Name (List2 A.ModuleName)
        | AmbiguousConstructor QName (List2 QName)
            -- ^ The list contains all interpretations of the name.
        | ClashingDefinition C.QName ClashingName (Maybe NiceDeclaration)
        | ClashingModule A.ModuleName A.ModuleName
        | DefinitionInDifferentModule A.QName
            -- ^ The given data/record definition rests in a different module than its signature.
        | DuplicateImports C.QName (List1 C.ImportedName)
        | InvalidPattern C.Pattern
        | InvalidPun ConstructorOrPatternSynonym C.QName
            -- ^ Expected the identifier to be a variable, not a constructor or pattern synonym.
        | RepeatedNamesInImportDirective (List1 (List2 C.ImportedName))
            -- ^ Some names are bound several times by an @import@/@open@ directive.
        | RepeatedVariablesInPattern (List1 C.Name)
        | CannotGeneralizeEtaExpandable A.QName Type
        | GeneralizationFailed Doc
        | GeneralizationPrepruneErrorRefinedContext (Closure MetaId)
        | GeneralizationPrepruneErrorCyclicDependencies (Closure MetaId)
        | GeneralizationPrepruneErrorFailedToInstantiate (Closure MetaId)
        | GeneralizeNotSupportedHere A.QName
        | GeneralizedVarInLetOpenedModule A.QName
        | MultipleFixityDecls (List1 (C.Name, Pair Fixity'))
        | MultiplePolarityPragmas (List1 C.Name)
        | ExplicitPolarityVsPragma QName
        | ConstructorNameOfNonRecord ResolvedName
    -- Concrete to Abstract errors
        | CannotQuote CannotQuote
        | CannotQuoteTerm CannotQuoteTerm
        | DeclarationsAfterTopLevelModule
        | IllegalDeclarationBeforeTopLevelModule
        | MissingTypeSignature MissingTypeSignatureInfo
        | NotAnExpression C.Expr
        | NotAValidLetBinding (Maybe NotAValidLetBinding)
        | NotAValidLetExpression NotAValidLetExpression
        | NotValidBeforeField NiceDeclaration
        | PrivateRecordField
        | QualifiedLocalModule
    -- Pattern synonym errors
        | AsPatternInPatternSynonym
        | DotPatternInPatternSynonym
        | BadArgumentsToPatternSynonym A.AmbiguousQName
        | TooFewArgumentsToPatternSynonym A.AmbiguousQName
        | CannotResolveAmbiguousPatternSynonym (List1 (A.QName, A.PatternSynDefn))
        | IllegalInstanceVariableInPatternSynonym C.Name
            -- ^ This variable is bound in the lhs of the pattern synonym in instance position,
            --   but not on the rhs.
            --   This is forbidden because expansion of pattern synonyms would not be faithful
            --   to availability of instances in instance search.
        | PatternSynonymArgumentShadows ConstructorOrPatternSynonym C.Name (List1 AbstractName)
            -- ^ A variable to be bound in the pattern synonym resolved on the rhs as name of
            --   a constructor or a pattern synonym.
            --   The resolvents are given in the list.
        | UnusedVariableInPatternSynonym C.Name
            -- ^ This variable is only bound on the lhs of the pattern synonym, not on the rhs.
        | UnboundVariablesInPatternSynonym (List1 A.Name)
            -- ^ These variables are only bound on the rhs of the pattern synonym, not on the lhs.
    -- Operator errors
        | NoParseForApplication (List2 C.Expr)
        | AmbiguousParseForApplication (List2 C.Expr) (List1 C.Expr)
        | NoParseForLHS LHSOrPatSyn [C.Pattern] C.Pattern
            -- ^ The list contains patterns that failed to be interpreted.
            --   If it is non-empty, the first entry could be printed as error hint.
        | AmbiguousParseForLHS LHSOrPatSyn C.Pattern (List2 C.Pattern)
            -- ^ Pattern and its possible interpretations.
        | AmbiguousProjection QName (List1 QName)
            -- ^ The list contains alternative interpretations of the name.
        | AmbiguousOverloadedProjection AmbiguousQName Doc
        | OperatorInformation [NotationSection] OperatorScope TypeError
            -- ^ The list of notations can be empty.
{- UNUSED
        | NoParseForPatternSynonym C.Pattern
        | AmbiguousParseForPatternSynonym C.Pattern [C.Pattern]
-}
    -- Usage errors
    -- Instance search errors
        | InstanceNoCandidate Type [(Term, TCErr)]
            -- ^ The list can be empty.
    -- Reflection errors
        | ExecError ExecError
        | UnquoteFailed UnquoteError
        | DeBruijnIndexOutOfScope Nat Telescope [Name]
            -- ^ The list can be empty.
        | MissingBindingsForTelescopeVariables (List1 Text)
    -- Language option errors
        | NeedOptionAllowExec
        | NeedOptionCopatterns
        | NeedOptionCubical Cubical String
            -- ^ Flavor of cubical needed for the given reason.
        | NeedOptionPatternMatching
        | NeedOptionIrrelevance
        | NeedOptionProp
        | NeedOptionRewriting
        | NeedOptionSizedTypes String
            -- ^ Need @--sized-types@ for the given reason.
        | NeedOptionTwoLevel
        | NeedOptionUniversePolymorphism
    -- Failure associated to warnings
        | NonFatalErrors (Set1 TCWarning)
    -- Instance search errors
        | InstanceSearchDepthExhausted Term Type Int
        | TriedToCopyConstrainedPrim QName
        | InvalidInstanceHeadType Type WhyInvalidInstanceType
    -- Interaction errors
        | InteractionError InteractionError
    -- Backend errors
        | BackendDoesNotSupportOnlyScopeChecking BackendName
            -- ^ The given backend does not support @--only-scope-checking@.
        | CubicalCompilationNotSupported Cubical
            -- ^ NYI: Compilation of files using the given flavor of 'Cubical'.
        | CustomBackendError BackendName Doc
            -- ^ Used for backend-specific errors. The string is the backend name.
        | GHCBackendError GHCBackendError
            -- ^ Errors raised by the GHC backend.
        | JSBackendError JSBackendError
            -- ^ Errors raised by the JS backend.
        | UnknownBackend BackendName (Set BackendName)
            -- ^ Unknown backend requested, known ones are in the 'Set'.
          deriving (Show, Generic)

-- | Name a 'ClashingDefinition' clashes with.
data ClashingName
  = ClashingAbstractName AbstractName
      -- ^ We have 'WhyInScope' information for the previously defined name.
  | ClashingQName        QName
      -- ^ We have no extra information for the previously defined name.
  deriving (Show, Generic)

-- | Extract the 'QName' from the 'ClashingName'.
clashingQName :: ClashingName -> QName
clashingQName = \case
  ClashingAbstractName x -> anameName x
  ClashingQName x -> x

-- | Reason for why the instance type is invalid.
data WhyInvalidInstanceType
  = ImproperInstHead
    -- ^ The type isn't headed by a local, a definition, or a postulate
    -- (e.g. it's a universe)
  | ImproperInstTele
    -- ^ The type we're looking for has a visible argument
  deriving (Show, Generic)

-- | Errors raised in @--interaction@ mode.
data InteractionError
  = CannotGive A.Expr
      -- ^ Failure of the 'give' interactive tactic.
  | CannotRefine String
      -- ^ Failure of the 'refine' interactive tactic.
  | CaseSplitError Doc
      -- ^ Failure of the 'makeCase' interactive tactic.
  | ExpectedIdentifier C.Expr
      -- ^ Expected the given expression to be an identifier.
  | ExpectedApplication
      -- ^ Expected an argument of the form @f e1 e2 .. en@.
  | NoActionForInteractionPoint InteractionId
      -- ^ Interaction point has not been reached during type checking.
  | NoSuchInteractionPoint InteractionId
      -- ^ 'InteractionId' does not resolve to an 'InteractionPoint'.
  | UnexpectedWhere
      -- ^ @where@ not allowed in hole.
  deriving (Show, Generic)

-- | Errors raised by the GHC backend.
data GHCBackendError
  = ConstructorCountMismatch QName [QName] [String]
      -- ^ The number of Haskell constructors ('String' list) does not match
      --   the number of constructors of the given data type.
  | NotAHaskellType Term WhyNotAHaskellType
      -- ^ GHC backend fails to represent given Agda type in Haskell.
  | WrongTypeOfMain QName Type
      -- ^ The type of @main@ should be @IO _@ ('QName') but is instead 'Type'.
  deriving (Show, Generic)

-- | Errors raised by the JS backend.
data JSBackendError
  = BadCompilePragma
  deriving (Show, Generic)

-- | Extra information for 'MissingTypeSignature' error.
data MissingTypeSignatureInfo
  = MissingDataSignature     C.Name
      -- ^ The @data@ definition for 'C.Name' lacks a data signature.
  | MissingRecordSignature   C.Name
      -- ^ The @record@ definition for 'C.Name' lacks a record signature.
  | MissingFunctionSignature C.LHS
      -- ^ The function lhs misses a type signature.
  deriving (Show, Generic)

-- | Extra information for 'NotAHaskellType' error.
data WhyNotAHaskellType
  = NoPragmaFor QName
  | WrongPragmaFor Range QName
  | BadLambda Term
  | BadMeta Term
  | BadDontCare Term
  | NotCompiled QName
  deriving (Show, Generic)

-- | Extra information for 'InvalidFileName' error.
data InvalidFileNameReason
  = DoesNotCorrespondToValidModuleName
  | RootNameModuleNotAQualifiedModuleName Text
  deriving (Show, Generic)

type DataOrRecordE = DataOrRecord' InductionAndEta

data InductionAndEta = InductionAndEta
  { recordInduction   :: Maybe Induction
  , recordEtaEquality :: EtaEquality
  } deriving (Show, Generic)

-- | Have local rewrite rules been invalidated?
--   TODO: It would be nice to track exactly which local rewrite rules get
--   invalidated so we don't have to recheck/refresh all of them
data RewsValid = RewsInvalid | RewsValid
  deriving Show

instance Semigroup RewsValid where
  RewsInvalid <> _ = RewsInvalid
  RewsValid   <> i = i

instance Monoid RewsValid where
  mappend = (<>)
  mempty  = RewsValid

rewsValid :: RewsValid -> Bool
rewsValid RewsInvalid = False
rewsValid RewsValid   = True

rewsInvalid :: RewsValid -> Bool
rewsInvalid RewsInvalid = True
rewsInvalid RewsValid   = False

data LocalRewriteInfo = LRewInfoUserWritten
  { lrewInfoContext :: Context
  , lrewInfoName    :: Maybe Name
  , lrewInfoType    :: Type
  } | LRewInfoSmartWith
  { lrewInfoPhase    :: SmartWithRewritePhase
  , lrewInfoEquation :: LocalEquation
  }
  deriving (Show, Generic)

lrewInfoOrigin :: LocalRewriteInfo -> LocalRewriteOrigin
lrewInfoOrigin LRewInfoUserWritten{} = LRewUserWritten
lrewInfoOrigin LRewInfoSmartWith{}   = LRewSmartWith

-- | Origin of the rewrite rule
--   Parameterised by the info for global rewrite rules (it is convenient
--   to remember the definition during checking, but when serialising we just
--   store the 'QName')
data RewriteOrigin' a
  = GlobalRewrite a
  | LocalRewrite LocalRewriteInfo
  deriving (Show, Generic, Functor)

type RewriteOrigin = RewriteOrigin' Definition
type SerialisableRewriteOrigin = RewriteOrigin' QName

isLocalRewrite :: RewriteOrigin' a -> Bool
isLocalRewrite (LocalRewrite  _) = True
isLocalRewrite (GlobalRewrite _) = False

isSmartWithRewrite :: RewriteOrigin' a -> Bool
isSmartWithRewrite (LocalRewrite i)  = lrewSmartWith $! lrewInfoOrigin i
isSmartWithRewrite (GlobalRewrite _) = False

data RewriteLHSNotNeutralReason
  = LHSConstructorHeaded
  | LHSUnderapplied
  deriving (Show, Generic, Enum, Bounded)

-- Reason, why rewrite rule is invalid
data IllegalRewriteRuleReason
  = LHSNotDefinitionOrConstructor
  | LHSNotNeutral RewriteLHSNotNeutralReason
  -- ^ For now this error message only applies to '--smart-with' rewrite rules
  -- I think it might make sense to extend this to other rewrite rules in the
  -- future (non-neutral LHSs are kinda broken)
  | VariablesNotBoundByLHS VarSet
  | VariablesBoundMoreThanOnce VarSet
  | VariablesBoundInSingleton VarSet
  | IntervalVariablesPresent VarSet
  | LHSReduces Term Term
  | HeadSymbolIsProjectionLikeFunction QName
  | HeadSymbolIsTypeConstructor QName
  | HeadSymbolContainsMetas QName
  | ConstructorParametersNotGeneral ConHead Args1
  | ContainsUnsolvedMetaVariables (Set1 MetaId)
  | BlockedOnProblems (Set1 ProblemId)
  | RequiresDefinitions (Set1 QName)
  | DoesNotTargetRewriteRelation
  | BeforeFunctionDefinition
  | BeforeMutualFunctionDefinition QName
  | DuplicateRewriteRule
  | LocalRewriteOutsideTelescope
  | SmartWithOccursFail SmartWithOccursFailInfo
  | RHSContainsClosures
    deriving (Show, Generic)

-- | Whether the --smart-with occurs fail was due to the LHS occuring in the
--   RHS or an earlier --smart-with rewrite
data SmartWithOccursFailInfo
  = OccursInRHS
  | OccursInEarlier LocalRewriteInfo
  deriving (Show, Generic)

-- | Boolean flag whether a name is ambiguous.
data IsAmbiguous
  = YesAmbiguous AmbiguousQName
  | NotAmbiguous
  deriving (Show, Generic)

-- Reason, why type for rewrite rule is incorrect
data IncorrectTypeForRewriteRelationReason
  = ShouldAcceptAtLeastTwoArguments
  | FinalTwoArgumentsNotVisible
  | TypeDoesNotEndInSort Type Telescope
    deriving (Show, Generic)

-- | Extra information for error 'CannotQuote'.
data CannotQuote
  = CannotQuoteAmbiguous AmbiguousQName
      -- ^ @quote@ is applied to a really ambiguous name.
  | CannotQuoteExpression A.Expr
      -- ^ @quote@ is applied to an expression that is not an unambiguous defined name.
  | CannotQuoteHidden
      -- ^ @quote@ is applied to a non-visible argument.
  | CannotQuoteNothing
      -- ^ @quote@ is unapplied.
  | CannotQuotePattern (NamedArg C.Pattern)
      -- ^ @quote@ is applied to a pattern that is not an unambiguous defined name.
    deriving (Show, Generic)

-- | Distinguish error message when parsing lhs or pattern synonym, resp.
data LHSOrPatSyn = IsLHS | IsPatSyn
  deriving (Eq, Show, Generic, Bounded, Enum)

-- | Type-checking errors.

data TCErr
  = TypeError
    { tcErrLocation :: CallStack
       -- ^ Location in the internal Agda source code where the error was raised
    , tcErrState    :: TCState
        -- ^ The state in which the error was raised.
    , tcErrClosErr  :: Closure TypeError
        -- ^ The environment in which the error as raised plus the error.
    }
  | ParserError ParseError
      -- ^ Error raised by the Happy parser.
  | GenericException String
      -- ^ Unspecific error without 'Range'.
  | IOException (Maybe TCState) Range E.IOException
      -- ^ The first argument is the state in which the error was raised.
  | PatternErr Blocker
      -- ^ The exception which is usually caught.
      --   Raised for pattern violations during unification ('assignV')
      --   but also in other situations where we want to backtrack.
      --   Contains an unblocker to control when the computation should
      --   be retried.

instance Show TCErr where
  show = \case
    TypeError _ _ e      -> prettyShow (envRange $ envColdEnv $ clEnv e) ++ ": " ++ show (clValue e)
    ParserError e        -> prettyShow e
    GenericException msg -> msg
    IOException _ r e    -> prettyShow r ++ ": " ++ showIOException e
    PatternErr{}         -> "Pattern violation (you shouldn't see this)"

instance HasRange TCErr where
  getRange (TypeError _ _ cl)  = envRange $ envColdEnv $ clEnv cl
  getRange (ParserError e)     = getRange e
  getRange GenericException{}  = noRange
  getRange (IOException _ r _) = r
  getRange PatternErr{}        = noRange

instance E.Exception TCErr

-- | Assorted warnings and errors to be displayed to the user
data WarningsAndNonFatalErrors = WarningsAndNonFatalErrors
  { tcWarnings     :: Set TCWarning
  , nonFatalErrors :: Set TCWarning
  }

instance Null WarningsAndNonFatalErrors where
  null (WarningsAndNonFatalErrors ws errs) = null ws && null errs
  empty = WarningsAndNonFatalErrors empty empty

------------------------------------------------------------------------------------------------------
-- * Accessing options
------------------------------------------------------------------------------------------------------

instance MonadIO m => HasOptions (TCMT m) where
  pragmaOptions = useTC stPragmaOptions
  {-# INLINE pragmaOptions #-}

  commandLineOptions = do
    p  <- useTC stPragmaOptions
    cl <- stPersistentOptions . stPersistentState <$> getTC
    return $ cl { optPragmaOptions = p }
  {-# SPECIALIZE commandLineOptions :: TCM CommandLineOptions #-}

-- HasOptions lifts through monad transformers
-- (see default signatures in the HasOptions class).

sizedTypesOption :: HasOptions m => m Bool
sizedTypesOption = optSizedTypes <$> pragmaOptions
{-# INLINE sizedTypesOption #-}

guardednessOption :: HasOptions m => m Bool
guardednessOption = optGuardedness <$> pragmaOptions
{-# INLINE guardednessOption #-}

withoutKOption :: HasOptions m => m Bool
withoutKOption = optWithoutK <$> pragmaOptions
{-# INLINE withoutKOption #-}

cubicalOption :: HasOptions m => m (Maybe Cubical)
cubicalOption = optCubical <$> pragmaOptions
{-# INLINE cubicalOption #-}

cubicalCompatibleOption :: HasOptions m => m Bool
cubicalCompatibleOption = optCubicalCompatible <$> pragmaOptions
{-# INLINE cubicalCompatibleOption #-}

enableCaching :: HasOptions m => m Bool
enableCaching = optCaching <$> pragmaOptions
{-# INLINE enableCaching #-}

rewritingOption :: HasOptions m => m Bool
rewritingOption = optRewriting <$> pragmaOptions
{-# INLINE rewritingOption #-}

localRewritingOption :: HasOptions m => m Bool
localRewritingOption = optLocalRewriting <$> pragmaOptions
{-# INLINE localRewritingOption #-}

smartWithOption :: HasOptions m => m Bool
smartWithOption = optSmartWith <$> pragmaOptions
{-# INLINE smartWithOption #-}

anyLocalRewritingOption :: HasOptions m => m Bool
anyLocalRewritingOption = (||) <$> localRewritingOption <*> smartWithOption
{-# INLINE anyLocalRewritingOption #-}

-- | Local or global rewriting is enabled
anyRewritingOption :: HasOptions m => m Bool
anyRewritingOption = (||) <$> rewritingOption <*> anyLocalRewritingOption
{-# INLINE anyRewritingOption #-}


-- * The reduce monad
------------------------------------------------------------------------------------------------------

-- | Environment of the reduce monad.
data ReduceEnv = ReduceEnv
  { redEnv  :: !TCEnv    -- ^ Read only access to environment.
  , redSt   :: !TCState  -- ^ Read only access to state (signature, metas...).
  , redSess :: !SessionState -- ^ Read only access to the *session* state (module - source maps, etc)
  , redPred :: !(Maybe (MetaId -> ReduceM Bool))
    -- ^ An optional predicate that is used by 'instantiate'' and
    -- 'instantiateFull'': meta-variables are only instantiated if
    -- they satisfy this predicate.
  }

mapRedEnv :: (TCEnv -> TCEnv) -> ReduceEnv -> ReduceEnv
mapRedEnv f s = s { redEnv = f (redEnv s) }
{-# INLINE mapRedEnv #-}

mapRedSt :: (TCState -> TCState) -> ReduceEnv -> ReduceEnv
mapRedSt f s = s { redSt = f (redSt s) }
{-# INLINE mapRedSt #-}

mapRedEnvSt :: (TCEnv -> TCEnv) -> (TCState -> TCState) -> ReduceEnv
            -> ReduceEnv
mapRedEnvSt f g (ReduceEnv e s sess p) = ReduceEnv (f e) (g s) sess p
{-# INLINE mapRedEnvSt #-}

-- Lenses
reduceEnv :: Lens' ReduceEnv TCEnv
reduceEnv f s = f (redEnv s) <&> \ e -> s { redEnv = e }
{-# INLINE reduceEnv #-}

reduceSt :: Lens' ReduceEnv TCState
reduceSt f s = f (redSt s) <&> \ e -> s { redSt = e }
{-# INLINE reduceSt #-}

newtype ReduceM a = ReduceM# { unReduceM :: ReduceEnv -> a }

pattern ReduceM :: (ReduceEnv -> a) -> ReduceM a
pattern ReduceM f <- ReduceM# f where
  ReduceM f = ReduceM# (oneShot \ !e -> f e)
{-# INLINE ReduceM #-}
{-# COMPLETE ReduceM #-}

{-# INLINE unKleisli #-}
unKleisli :: (a -> ReduceM b) -> ReduceM (a -> b)
unKleisli f = ReduceM \env x -> unReduceM (f x) env

onReduceEnv :: (ReduceEnv -> ReduceEnv) -> ReduceM a -> ReduceM a
onReduceEnv f (ReduceM m) = ReduceM \e -> m $! f e
{-# INLINE onReduceEnv #-}

fmapReduce :: (a -> b) -> ReduceM a -> ReduceM b
fmapReduce f (ReduceM m) = ReduceM \e -> f $! m e
{-# INLINE fmapReduce #-}

-- Andreas, 2021-05-12, issue #5379:
-- It seems more stable to force to evaluate @mf <*> ma@
-- from left to right, for the sake of printing
-- debug messages in order.
apReduce :: ReduceM (a -> b) -> ReduceM a -> ReduceM b
apReduce (ReduceM f) (ReduceM x) = ReduceM \e ->
  let g = f e
      a = x e
  in  g `pseq` a `pseq` g a
{-# INLINE apReduce #-}


-- Andreas, 2021-05-12, issue #5379
-- Since the MonadDebug instance of ReduceM is implemented via
-- unsafePerformIO, we need to force results that later
-- computations do not depend on, otherwise we lose debug messages.
thenReduce :: ReduceM a -> ReduceM b -> ReduceM b
thenReduce (ReduceM x) (ReduceM y) = ReduceM \e -> x e `pseq` y e
{-# INLINE thenReduce #-}


-- Andreas, 2021-05-14:
-- `seq` does not force evaluation order, the optimizier is allowed to replace
-- @
--    a `seq` b`
-- @
-- by:
-- @
--    b `seq` a `seq` b
-- @
-- see https://hackage.haskell.org/package/parallel/docs/Control-Parallel.html
--
-- In contrast, `pseq` is only strict in its first argument, so such a permutation
-- is forbidden.
-- If we want to ensure that debug messages are printed before exceptions are
-- propagated, we need to use `pseq`, as in:
-- @
--    unsafePerformIO (putStrLn "Black hawk is going down...") `pseq` throw HitByRPG
-- @
beforeReduce :: ReduceM a -> ReduceM b -> ReduceM a
beforeReduce (ReduceM x) (ReduceM y) = ReduceM $ \ e ->
  let a = x e
  in  a `pseq` y e `pseq` a
{-# INLINE beforeReduce #-}

bindReduce :: ReduceM a -> (a -> ReduceM b) -> ReduceM b
bindReduce (ReduceM m) f = ReduceM $ \ e -> unReduceM (f $! m e) e
{-# INLINE bindReduce #-}

instance Functor ReduceM where
  fmap = fmapReduce

instance Applicative ReduceM where
  pure x = ReduceM (const x)
  (<*>) = apReduce
  (*>)  = thenReduce
  (<*)  = beforeReduce

instance Monad ReduceM where
  return = pure
  (>>=) = bindReduce
  (>>) = (*>)

instance MonadFail ReduceM where
  fail = error

instance ReadTCState ReduceM where
  getTCState = ReduceM redSt
  getSessionState = ReduceM redSess

  locallyTCState l f = onReduceEnv $ mapRedSt $ over l f

instance ExpandCase a => ExpandCase (ReduceM a) where
  type Result (ReduceM a) = Result a
  {-# INLINE expand #-}
  expand k =
    ReduceM (oneShot \ ~r ->
     expand @a (oneShot \deflateA -> let r' = r in k (oneShot \act -> deflateA (unReduceM act r'))))

runReduceM :: ReduceM a -> TCM a
runReduceM m = TCM $ \ r e -> do
  s <- Strict.readIORef r
  sess <- readAtomic (stPersistentSession (stPersistentState s))
  E.evaluate $ unReduceM m $ ReduceEnv e s sess Nothing
  -- Andreas, 2021-05-13, issue #5379
  -- This was the following, which is apparently not strict enough
  -- to force all unsafePerformIOs...
  -- runReduceM m = do
  --   e <- askTC
  --   s <- getTC
  --   return $! unReduceM m (ReduceEnv e s)

instance MonadTCEnv ReduceM where
  {-# INLINE askTC #-}
  askTC   = ReduceM redEnv
  {-# INLINE localTC #-}
  localTC = onReduceEnv . mapRedEnv

-- Andrea comments (https://github.com/agda/agda/issues/1829#issuecomment-522312084):
--
--   useR forces the result of projecting the lens,
--   this usually prevents retaining the whole structure when we only need a field.
--
-- This fixes (or contributes to the fix of) the space leak issue #1829 (caching).
useR :: (ReadTCState m) => Lens' TCState a -> m a
useR l = do
  !x <- getTCState <&> (^. l)
  return x
{-# INLINE useR #-}

askR :: ReduceM ReduceEnv
askR = ReduceM ask
{-# INLINE askR #-}

localR :: (ReduceEnv -> ReduceEnv) -> ReduceM a -> ReduceM a
localR f = ReduceM . local f . unReduceM
{-# INLINE localR #-}

instance HasOptions ReduceM where
  pragmaOptions      = useR stPragmaOptions
  commandLineOptions = do
    p  <- useR stPragmaOptions
    cl <- stPersistentOptions . stPersistentState <$> getTCState
    return $ cl{ optPragmaOptions = p }

class ( Applicative m
      , MonadTCEnv m
      , ReadTCState m
      , HasOptions m
      ) => MonadReduce m where
  liftReduce :: ReduceM a -> m a

  default liftReduce :: (MonadTrans t, MonadReduce n, t n ~ m) => ReduceM a -> m a
  liftReduce = lift . liftReduce

instance MonadReduce ReduceM where
  liftReduce = id

instance MonadReduce m => MonadReduce (ChangeT m)
instance MonadReduce m => MonadReduce (ExceptT err m)
instance MonadReduce m => MonadReduce (IdentityT m)
instance MonadReduce m => MonadReduce (ListT m)
instance MonadReduce m => MonadReduce (MaybeT m)
instance MonadReduce m => MonadReduce (ReaderT r m)
instance MonadReduce m => MonadReduce (StateT w m)
instance (Monoid w, MonadReduce m) => MonadReduce (WriterT w m)
instance MonadReduce m => MonadReduce (Strict.ReaderT r m)
instance MonadReduce m => MonadReduce (Strict.StateT w m)
instance (Monoid w, MonadReduce m) => MonadReduce (Strict.WriterT w m)
instance MonadReduce m => MonadReduce (BlockT m)

----------------------------------------------------------------------------------------------------
-- * Monad with read-only 'TCEnv'
----------------------------------------------------------------------------------------------------

-- | @MonadTCEnv@ made into its own dedicated service class.
--   This allows us to use 'MonadReader' for 'ReaderT' extensions of @TCM@.
class Monad m => MonadTCEnv m where
  askTC   :: m TCEnv
  localTC :: (TCEnv -> TCEnv) -> m a -> m a

  default askTC :: (MonadTrans t, MonadTCEnv n, t n ~ m) => m TCEnv
  askTC = lift askTC

  default localTC
    :: (MonadTransControl t, MonadTCEnv n, t n ~ m)
    =>  (TCEnv -> TCEnv) -> m a -> m a
  localTC = liftThrough . localTC

instance MonadTCEnv m => MonadTCEnv (ChangeT m)
instance MonadTCEnv m => MonadTCEnv (ExceptT err m)
instance MonadTCEnv m => MonadTCEnv (IdentityT m)
instance MonadTCEnv m => MonadTCEnv (MaybeT m)
instance MonadTCEnv m => MonadTCEnv (ReaderT r m)
instance MonadTCEnv m => MonadTCEnv (StateT s m)
instance (Monoid w, MonadTCEnv m) => MonadTCEnv (WriterT w m)
instance MonadTCEnv m => MonadTCEnv (Strict.ReaderT r m)
instance MonadTCEnv m => MonadTCEnv (Strict.StateT s m)
instance (Monoid w, MonadTCEnv m) => MonadTCEnv (Strict.WriterT w m)

instance MonadTCEnv m => MonadTCEnv (ListT m) where
  localTC = mapListT . localTC

{-# INLINE asksTC #-}
asksTC :: MonadTCEnv m => (TCEnv -> a) -> m a
asksTC f = f <$> askTC

{-# INLINE viewTC #-}
viewTC :: MonadTCEnv m => Lens' TCEnv a -> m a
viewTC l = asksTC (^. l)

{-# INLINE locallyTC #-}
-- | Modify the lens-indicated part of the @TCEnv@ in a subcomputation.
locallyTC :: MonadTCEnv m => Lens' TCEnv a -> (a -> a) -> m b -> m b
locallyTC l = localTC . over l

----------------------------------------------------------------------------------------------------
-- * Monad with mutable 'TCState'
----------------------------------------------------------------------------------------------------

-- | @MonadTCState@ made into its own dedicated service class.
--   This allows us to use 'MonadState' for 'StateT' extensions of @TCM@.
class Monad m => MonadTCState m where
  getTC :: m TCState
  putTC :: TCState -> m ()
  modifyTC :: (TCState -> TCState) -> m ()

  {-# INLINE getTC #-}
  default getTC :: (MonadTrans t, MonadTCState n, t n ~ m) => m TCState
  getTC = lift getTC

  {-# INLINE putTC #-}
  default putTC :: (MonadTrans t, MonadTCState n, t n ~ m) => TCState -> m ()
  putTC = lift . putTC

  {-# INLINE modifyTC #-}
  default modifyTC :: (MonadTrans t, MonadTCState n, t n ~ m) => (TCState -> TCState) -> m ()
  modifyTC = lift . modifyTC

instance MonadTCState m => MonadTCState (MaybeT m)
instance MonadTCState m => MonadTCState (ListT m)
instance MonadTCState m => MonadTCState (ExceptT err m)
instance MonadTCState m => MonadTCState (ReaderT r m)
instance MonadTCState m => MonadTCState (StateT s m)
instance (Monoid w, MonadTCState m) => MonadTCState (WriterT w m)
instance MonadTCState m => MonadTCState (ChangeT m)
instance MonadTCState m => MonadTCState (IdentityT m)
instance MonadTCState m => MonadTCState (Strict.ReaderT r m)
instance MonadTCState m => MonadTCState (Strict.StateT s m)
instance (Monoid w, MonadTCState m) => MonadTCState (Strict.WriterT w m)


{-# INLINE getsTC #-}
-- ** @TCState@ accessors (no lenses)
getsTC :: ReadTCState m => (TCState -> a) -> m a
getsTC f = f <$> getTCState

{-# INLINE modifyTC' #-}
-- | A variant of 'modifyTC' in which the computation is strict in the
-- new state.
modifyTC' :: MonadTCState m => (TCState -> TCState) -> m ()
modifyTC' f = do
  s' <- getTC
  putTC $! f s'

-- SEE TC.Monad.State
-- -- | Restore the 'TCState' after computation.
-- localTCState :: MonadTCState m => m a -> m a
-- localTCState = bracket_ getTC putTC

-- ** @TCState@ accessors via lenses

{-# INLINE useTC #-}
useTC :: ReadTCState m => Lens' TCState a -> m a
useTC l = do
  !x <- getsTC (^. l)
  return x

infix 4 `setTCLens`

{-# INLINE setTCLens #-}
-- | Overwrite the part of the 'TCState' focused on by the lens.
setTCLens :: MonadTCState m => Lens' TCState a -> a -> m ()
setTCLens l = modifyTC . set l

{-# INLINE setTCLens' #-}
-- | Overwrite the part of the 'TCState' focused on by the lens
-- (strictly).
setTCLens' :: MonadTCState m => Lens' TCState a -> a -> m ()
setTCLens' l = modifyTC' . set l

{-# INLINE modifyTCLens #-}
-- | Modify the part of the 'TCState' focused on by the lens.
modifyTCLens :: MonadTCState m => Lens' TCState a -> (a -> a) -> m ()
modifyTCLens l = modifyTC . over l

{-# INLINE modifyTCLens' #-}
-- | Modify the part of the 'TCState' focused on by the lens
-- (strictly).
modifyTCLens' :: MonadTCState m => Lens' TCState a -> (a -> a) -> m ()
modifyTCLens' l = modifyTC' . over l

{-# INLINE modifyTCLensM #-}
-- | Modify a part of the state monadically.
--
--   This is an instance of 'Agda.Utils.Lens.%=='.
modifyTCLensM :: (MonadTCState m, ReadTCState m) => Lens' TCState a -> (a -> m a) -> m ()
modifyTCLensM l f = useTC l >>= f >>= setTCLens l
  -- Note:
  -- The implementation @getTC >>= l f >>= putTC@ loses state changes
  -- contained in @f@, see https://github.com/agda/agda/pull/7470#discussion_r1747232483

{-# INLINE stateTCLens #-}
-- | Modify the part of the 'TCState' focused on by the lens, and return some result.
stateTCLens :: (MonadTCState m, ReadTCState m) => Lens' TCState a -> (a -> (r , a)) -> m r
stateTCLens l f = stateTCLensM l $ return . f

{-# INLINE stateTCLensM #-}
-- | Modify a part of the state monadically, and return some result.
--
--   This is an instance of 'Agda.Utils.Lens.%%='.
stateTCLensM :: (MonadTCState m, ReadTCState m) => Lens' TCState a -> (a -> m (r , a)) -> m r
stateTCLensM l f = do
  a <- useTC l
  (result , a') <- f a
  result <$ setTCLens l a'

{-# INLINE useSession #-}
-- | Access a part of the 'SessionState' through a lens.
useSession :: ReadTCState m => Lens' SessionState a -> m a
useSession l = view l <$!> getSessionState

class ReadTCState m => ModifySession m where
  -- | Modify a part of the 'SessionState' through a lens. If the
  -- continuation fails, modifications to the *session* state are reset.
  -- Other monadic states will not necessarily be reverted.
  --
  -- This function keeps an **exclusive** lock on the session state
  -- **for the entire execution of the continuation**, regardless of
  -- what the given lens focuses on.
  --
  -- No thread can access **any** part of the session state while
  -- 'stateSessionLensM' is executing. This includes the continuation!
  -- Nested applications of this function **will always** deadlock.
  --
  -- This function is strict in the modification to the session state,
  -- and the exclusive lock on the session state is maintained for the
  -- duration of forcing the new session state.
  --
  -- This function has a few variants if less flexibility is required:
  -- * 'stateSessionLens' takes a pure modification function.
  -- * 'modifySession' does not allow returning an additional result.
  stateSessionLensM :: Lens' SessionState a -> (a -> m (r, a)) -> m r

instance (MonadIO m, Catch.MonadMask m) => ModifySession (TCMT m) where

  -- The heavy lifting for synchronization and atomicity is handled by
  -- 'modifyAtomic', we just have to thread the TCM part of the state
  -- through.
  stateSessionLensM :: Lens' SessionState a -> (a -> TCMT m (r, a)) -> TCMT m r
  stateSessionLensM l f = TCM \st env -> do
    mv <- stPersistentSession . stPersistentState <$> liftIO (Strict.readIORef st)
    modifyAtomic mv \sess -> do
      (ret, new) <- unTCM (f $! sess ^. l) st env
      let sess' = set l new sess
      sess' `seq` pure (sess', ret)

instance ModifySession m => ModifySession (StateT s m) where
  stateSessionLensM l k = StateT \s -> stateSessionLensM l \v ->
    runStateT (k v) s <&> \((r, a), s) -> ((r, s), a)

instance ModifySession m => ModifySession (MaybeT m) where
  stateSessionLensM l k = MaybeT $ stateSessionLensM l \v -> runMaybeT (k v) >>= \case
    Just (r, a) -> pure (Just r, a)
    Nothing     -> pure (Nothing, v)

{-# INLINE stateSessionLens #-}
-- | Like 'stateSessionLensM', but the modification function is not
-- allowed to perform effects.
stateSessionLens :: ModifySession m => Lens' SessionState a -> (a -> (r, a)) -> m r
stateSessionLens l f = stateSessionLensM l $ pure . f

{-# INLINE modifySession #-}
-- | Like 'stateSessionLens', but the modification function can not
-- return an extra result.
modifySession :: ModifySession m => Lens' SessionState a -> (a -> a) -> m ()
modifySession l f = stateSessionLens l $ pure . f

{-# INLINE setSession #-}
-- | Like 'modifySession', but with a constant new value.
--
-- If the computation of the new value depends on a previous
-- 'useSession', this function is prone to suffering from time-of-check
-- vs. time-of-use issues. Prefer the 'stateSessionLensM' family of
-- functions instead.
setSession :: ModifySession m => Lens' SessionState a -> a -> m ()
setSession l v = modifySession l (const v)

----------------------------------------------------------------------------------------------------
-- ** Monad with capability to block a computation
----------------------------------------------------------------------------------------------------

class Monad m => MonadBlock m where

  -- | `patternViolation b` aborts the current computation
  patternViolation :: Blocker -> m a

  {-# INLINE patternViolation #-}
  default patternViolation :: (MonadTrans t, MonadBlock n, m ~ t n) => Blocker -> m a
  patternViolation = lift . patternViolation

  -- | `catchPatternErr handle m` runs m, handling pattern violations
  --    with `handle` (doesn't roll back the state)
  catchPatternErr :: (Blocker -> m a) -> m a -> m a

newtype BlockT m a = BlockT { unBlockT :: ExceptT Blocker m a }
  deriving ( Functor, Applicative, Monad, MonadTrans -- , MonadTransControl -- requires GHC >= 8.2
           , MonadIO, MonadFail
           , ReadTCState, HasOptions
           , MonadTCEnv, MonadTCState, MonadTCM
           )

instance Monad m => MonadBlock (BlockT m) where
  patternViolation = BlockT . throwError
  catchPatternErr h f = BlockT $ catchError (unBlockT f) (unBlockT . h)

instance Monad m => MonadBlock (ExceptT TCErr m) where
  patternViolation = throwError . PatternErr
  catchPatternErr h f = catchError f $ \case
    PatternErr b -> h b
    err          -> throwError err

runBlocked :: BlockT m a -> m (Either Blocker a)
runBlocked = runExceptT . unBlockT
{-# INLINE runBlocked #-}

instance MonadBlock m => MonadBlock (MaybeT m) where
  catchPatternErr h m = MaybeT $ catchPatternErr (runMaybeT . h) $ runMaybeT m

instance MonadBlock m => MonadBlock (ReaderT e m) where
  catchPatternErr h m = ReaderT $ \ e ->
    let run = flip runReaderT e in catchPatternErr (run . h) (run m)

instance MonadBlock m => MonadBlock (Strict.ReaderT e m) where
  catchPatternErr h m = Strict.ReaderT (oneShot \e ->
    let run = flip Strict.runReaderT e; {-# INLINE run #-}
    in catchPatternErr (run . h) (run m))

instance MonadFileId m => MonadFileId (BlockT m)
----------------------------------------------------------------------------------------------------
-- * Type checking monad transformer
----------------------------------------------------------------------------------------------------

-- | The type checking monad transformer.
-- Adds readonly 'TCEnv' and mutable 'TCState'.
newtype TCMT m a = TCM# { unTCM# :: MutVar# RealWorld TCState -> TCEnv -> m a }

pattern TCM :: (Strict.IORef TCState -> TCEnv -> m a) -> TCMT m a
pattern TCM f <- TCM# ((\f (Strict.StrictIORef (IORef (STRef r))) e -> f r e) -> f) where
  TCM f = TCM# (oneShot \s -> oneShot \ !e -> f (Strict.StrictIORef (IORef (STRef s))) e)
{-# INLINE TCM #-}
{-# COMPLETE TCM #-}

{-# INLINE unTCM #-}
unTCM :: TCMT m a -> Strict.IORef TCState -> TCEnv -> m a
unTCM (TCM f) = f

-- | Type checking monad.
type TCM = TCMT IO

instance ExpandCase (TCM a) where
  type Result (TCM a) = IO a
  {-# INLINE expand #-}
  expand k = TCM# (oneShot \s -> oneShot \ !e -> k (oneShot (\(TCM# act) -> act s e)))


-- 9.14 cannot do this specialization with {-# LANGUAGE DeepSubsumption #-}
-- https://gitlab.haskell.org/ghc/ghc/-/issues/26349
-- #if __GLASGOW_HASKELL__ < 914
{-# SPECIALIZE INLINE mapTCMT :: (forall a. IO a -> IO a) -> TCM a -> TCM a #-}
-- #endif
mapTCMT :: (forall a. m a -> n a) -> TCMT m a -> TCMT n a
mapTCMT f (TCM m) = TCM $ \ s e -> f (m s e)

pureTCM :: MonadIO m => (TCState -> TCEnv -> a) -> TCMT m a
pureTCM f = TCM $ \ r e -> do
  s <- liftIO $ Strict.readIORef r
  return (f s e)
{-# INLINE pureTCM #-}

-- One goal of the definitions and pragmas below is to inline the
-- monad operations as much as possible. This doesn't seem to have a
-- large effect on the performance of the normal executable, but (at
-- least on one machine/configuration) it has a massive effect on the
-- performance of the profiling executable [1], and reduces the time
-- attributed to bind from over 90% to about 25%.
--
-- [1] When compiled with -auto-all and run with -p: roughly 750%
-- faster for one example.

returnTCMT :: Applicative m => a -> TCMT m a
returnTCMT = \x -> TCM $ \_ _ -> pure x
{-# INLINE returnTCMT #-}

bindTCMT :: Monad m => TCMT m a -> (a -> TCMT m b) -> TCMT m b
bindTCMT = \(TCM m) k -> TCM $ \r e -> m r e >>= \x -> unTCM (k x) r e
{-# INLINE bindTCMT #-}

thenTCMT :: Applicative m => TCMT m a -> TCMT m b -> TCMT m b
thenTCMT = \(TCM m1) (TCM m2) -> TCM $ \r e -> m1 r e *> m2 r e
{-# INLINE thenTCMT #-}

instance Functor m => Functor (TCMT m) where
  fmap = fmapTCMT; {-# INLINE fmap #-}

fmapTCMT :: Functor m => (a -> b) -> TCMT m a -> TCMT m b
fmapTCMT = \f (TCM m) -> TCM $ \r e -> fmap f (m r e)
{-# INLINE fmapTCMT #-}

instance Applicative m => Applicative (TCMT m) where
  pure  = returnTCMT; {-# INLINE pure #-}
  (<*>) = apTCMT; {-# INLINE (<*>) #-}

apTCMT :: Applicative m => TCMT m (a -> b) -> TCMT m a -> TCMT m b
apTCMT = \(TCM mf) (TCM m) -> TCM $ \r e -> mf r e <*> m r e
{-# INLINE apTCMT #-}

instance MonadTrans TCMT where
    lift m = TCM $ \_ _ -> m; {-# INLINE lift #-}

-- We want a special monad implementation of fail.
-- Andreas, 2022-02-02, issue #5659:
-- @transformers-0.6@ requires exactly a @Monad@ superclass constraint here
-- if we want @instance MonadTrans TCMT@.
instance Monad m => Monad (TCMT m) where
    return = pure; {-# INLINE return #-}
    (>>=)  = bindTCMT; {-# INLINE (>>=) #-}
    (>>)   = (*>); {-# INLINE (>>) #-}

instance MonadFail TCM where
  fail = internalError
  {-# INLINE fail #-}

instance MonadIO m => MonadIO (TCMT m) where
  liftIO m = TCM $ \ s env -> do
    liftIO $ wrap s (env ^. eRange) $ do
      x <- m
      x `seq` return x
    where
      wrap s r m = E.catch m $ \ err -> do
        s <- Strict.readIORef s
        E.throwIO $ IOException (Just s) r err

instance MonadIO m => MonadTCEnv (TCMT m) where
  askTC             = TCM $ \ _ e -> return e; {-# INLINE askTC #-}
  localTC f (TCM m) = TCM $ \ s e -> m s (f e); {-# INLINE localTC #-}

instance MonadIO m => MonadTCState (TCMT m) where
  getTC   = TCM $ \ r _e -> liftIO (Strict.readIORef r); {-# INLINE getTC #-}
  putTC s = TCM $ \ r _e -> liftIO (Strict.writeIORef r s); {-# INLINE putTC #-}
  modifyTC f = putTC . f =<< getTC; {-# INLINE modifyTC #-}

instance MonadIO m => ReadTCState (TCMT m) where
  getTCState = getTC; {-# INLINE getTCState #-}
  locallyTCState l f = bracket_ (useTC l <* modifyTCLens l f) (setTCLens l); {-# INLINE locallyTCState #-}

  getSessionState = do
    mv <- getsTC (stPersistentSession . stPersistentState)
    readAtomic mv

instance MonadBlock TCM where
  {-# inline patternViolation #-}
  patternViolation b = throwError (PatternErr b)
  {-# INLINE catchPatternErr #-}
  catchPatternErr = \handle v ->
       catchError_ v \case
            -- Not putting s (which should really be the what's already there) makes things go
            -- a lot slower (+20% total time on standard library). How is that possible??
            -- The problem is most likely that there are internal catchErrors which forgets the
            -- state. catchError should preserve the state on pattern violations.
           PatternErr u -> handle u
           err -> throwError err

instance MonadError TCErr TCM where
  {-# INLINE throwError #-}
  throwError = liftIO . E.throwIO
  {-# INLINE catchError #-}
  catchError m h = TCM \r e -> do  -- now we are in the monad m
    oldState <- liftIO $ Strict.readIORef r
    unTCM m r e `E.catch` \err -> do
      -- Reset the state, but do not forget changes to the persistent
      -- component. Not for pattern violations.
      case err of
        PatternErr{} -> return ()
        _            -> do
          newState <- Strict.readIORef r
          Strict.writeIORef r oldState { stPersistentState = stPersistentState newState }
      unTCM (h err) r e

-- | Like 'catchError', but resets the state completely before running the handler.
--   This means it also loses changes to the 'stPersistentState'.
--
--   The intended use is to catch internal errors during debug printing.
--   In debug printing, we are not expecting state changes.
instance CatchImpossible TCM where
  catchImpossibleJust f m h = TCM $ \ r e -> do
    -- save the state
    s <- Strict.readIORef r
    catchImpossibleJust f (unTCM m r e) $ \ err -> do
      Strict.writeIORef r s
      unTCM (h err) r e

instance MonadIO m => MonadReduce (TCMT m) where
  liftReduce = liftTCM . runReduceM; {-# INLINE liftReduce #-}

instance (IsString a, MonadIO m) => IsString (TCMT m a) where
  fromString s = return (fromString s)

-- | Strict (non-shortcut) semigroup.
--
--   Note that there might be a lazy alternative, e.g.,
--   for TCM All we might want 'Agda.Utils.Monad.and2M' as concatenation,
--   to shortcut conjunction in case we already have 'False'.
--
instance {-# OVERLAPPABLE #-} (MonadIO m, Semigroup a) => Semigroup (TCMT m a) where
  (<>) = liftA2 (<>)

-- | Strict (non-shortcut) monoid.
instance {-# OVERLAPPABLE #-} (MonadIO m, Monoid a) => Monoid (TCMT m a) where
  mempty  = pure mempty
  mappend = (<>)
  mconcat = mconcat <.> sequence

instance {-# OVERLAPPABLE #-} (MonadIO m, Null a) => Null (TCMT m a) where
  empty = return empty
  null  = __IMPOSSIBLE__

{-# INLINE catchError_ #-}
-- | Preserve the state of the failing computation.
catchError_ :: TCM a -> (TCErr -> TCM a) -> TCM a
catchError_ m h = TCM \r e ->
  unTCM m r e
  `E.catch` \err -> unTCM (h err) r e

{-# INLINE finally_ #-}
-- | Execute a finalizer even when an exception is thrown.
--   Does not catch any errors.
--   In case both the regular computation and the finalizer
--   throw an exception, the one of the finalizer is propagated.
finally_ :: TCM a -> TCM b -> TCM a
finally_ m f = do
    x <- m `catchError_` \ err -> f >> throwError err
    _ <- f
    return x

-- | Embedding a TCM computation.

class ( Applicative tcm, MonadIO tcm
      , MonadTCEnv tcm
      , MonadTCState tcm
      , HasOptions tcm
      ) => MonadTCM tcm where
    liftTCM :: TCM a -> tcm a

    default liftTCM :: (MonadTCM m, MonadTrans t, tcm ~ t m) => TCM a -> tcm a
    liftTCM = lift . liftTCM
    {-# INLINE liftTCM #-}

{-# RULES "liftTCM/id" liftTCM = id #-}
instance MonadIO m => MonadTCM (TCMT m) where
    liftTCM = mapTCMT liftIO
    {-# INLINE liftTCM #-}

instance MonadTCM tcm => MonadTCM (ChangeT tcm)
instance MonadTCM tcm => MonadTCM (ExceptT err tcm)
instance MonadTCM tcm => MonadTCM (IdentityT tcm)
instance MonadTCM tcm => MonadTCM (ListT tcm)
instance MonadTCM tcm => MonadTCM (MaybeT tcm)
instance MonadTCM tcm => MonadTCM (ReaderT r tcm)
instance MonadTCM tcm => MonadTCM (StateT s tcm)
instance (Monoid w, MonadTCM tcm) => MonadTCM (WriterT w tcm)
instance MonadTCM tcm => MonadTCM (Strict.ReaderT r tcm)
instance MonadTCM tcm => MonadTCM (Strict.StateT s tcm)
instance (Monoid w, MonadTCM tcm) => MonadTCM (Strict.WriterT w tcm)

-- | We store benchmark statistics in an IORef.
--   This enables benchmarking pure computation, see
--   "Agda.Benchmarking".
instance MonadBench TCM where
  type BenchPhase TCM = Phase
  getBenchmark = liftIO $ getBenchmark
  putBenchmark = liftIO . putBenchmark
  finally = finally_

instance Null (TCM Doc) where
  empty = return empty
  null = __IMPOSSIBLE__

internalError :: (HasCallStack, MonadTCError m) => String -> m a
internalError s = withCallerCallStack $ \ loc ->
  typeError' loc $ InternalError s

-- | The constraints needed for 'typeError' and similar.
type MonadTCError m = (MonadTCEnv m, ReadTCState m, MonadError TCErr m)

-- | Utility function for 1-arg constructed type errors.
-- Note that the @HasCallStack@ constraint is on the *resulting* function.
locatedTypeError :: MonadTCError m => (a -> TypeError) -> (HasCallStack => a -> m b)
locatedTypeError f e = withCallerCallStack (flip typeError' (f e))

{-# SPECIALIZE typeError' :: CallStack -> TypeError -> TCM a #-}
typeError' :: MonadTCError m => CallStack -> TypeError -> m a
typeError' loc err = throwError =<< typeError'_ loc err

{-# SPECIALIZE typeError :: HasCallStack => TypeError -> TCM a #-}
typeError :: (HasCallStack, MonadTCError m) => TypeError -> m a
typeError err = withCallerCallStack $ \loc -> throwError =<< typeError'_ loc err

{-# SPECIALIZE typeError'_ :: CallStack -> TypeError -> TCM TCErr #-}
typeError'_ :: (MonadTCEnv m, ReadTCState m) => CallStack -> TypeError -> m TCErr
typeError'_ loc err = TypeError loc <$> getTCState <*> buildClosure err

{-# SPECIALIZE typeError_ :: HasCallStack => TypeError -> TCM TCErr #-}
typeError_ :: (HasCallStack, MonadTCEnv m, ReadTCState m) => TypeError -> m TCErr
typeError_ = withCallerCallStack . flip typeError'_

interactionError :: (HasCallStack, MonadTCError m) => InteractionError -> m a
interactionError = locatedTypeError InteractionError

syntaxError :: (HasCallStack, MonadTCError m) => String -> m a
syntaxError = locatedTypeError SyntaxError

unquoteError :: (HasCallStack, MonadTCError m) => UnquoteError -> m a
unquoteError = locatedTypeError UnquoteFailed

execError :: (HasCallStack, MonadTCError m) => ExecError -> m a
execError = locatedTypeError ExecError

-- | Running the type checking monad (most general form).
{-# SPECIALIZE runTCM :: TCEnv -> TCState -> TCM a -> IO (a, TCState) #-}
runTCM :: MonadIO m => TCEnv -> TCState -> TCMT m a -> m (a, TCState)
runTCM e s m = do
  r <- liftIO $ Strict.newIORef s
  a <- unTCM m r e
  s <- liftIO $ Strict.readIORef r
  return (a, s)

-- | Running the type checking monad on toplevel (with initial state).
runTCMTop :: TCM a -> IO (Either TCErr a)
runTCMTop m = (Right <$> runTCMTop' m) `E.catch` (return . Left)

runTCMTop' :: MonadIO m => TCMT m a -> m a
runTCMTop' m = do
  r <- liftIO $ Strict.newIORef =<< initStateIO
  unTCM m r initEnv

-- | 'runSafeTCM' runs a safe 'TCM' action (a 'TCM' action which
--   cannot fail, except that it might raise 'IOException's) in the
--   initial environment.

runSafeTCM :: TCM a -> TCState -> IO (a, TCState)
runSafeTCM m st =
  runTCM initEnv st m `E.catch` \(e :: TCErr) -> case e of
    IOException _ _ err -> E.throwIO err
    _                   -> __IMPOSSIBLE__

-- | Runs the computation in a separate thread, with a /copy/ of the
-- 'TCState' of the calling thread.
--
-- Modifications of the 'TCState' performed by the detached computation
-- (e.g. creation of metas) are invisible to the parent thread, and to
-- any of its siblings. They will be "discarded" when the thread
-- finishes.
-- It is thus important to ensure that any results returned out-of-band
-- by the child thread are valid in an arbitrary TC state.
--
-- The detached thread has read-write, synchronised access to the
-- 'SessionState'.

forkTCM :: TCM () -> TCM ()
forkTCM m = do
  s <- getTC
  e <- askTC
  liftIO $ void $ forkIO $ void $ runTCM e s m

----------------------------------------------------------------------------------------------------
-- * Interaction Callback
----------------------------------------------------------------------------------------------------

-- | Callback fuction to call when there is a response
--   to give to the interactive frontend.
--
--   Note that the response is given in pieces and incrementally,
--   so the user can have timely response even during long computations.
--
--   Typical 'InteractionOutputCallback' functions:
--
--    * Convert the response into a 'String' representation and
--      print it on standard output
--      (suitable for inter-process communication).
--
--    * Put the response into a mutable variable stored in the
--      closure of the 'InteractionOutputCallback' function.
--      (suitable for intra-process communication).

type InteractionOutputCallback = Response_boot TCErr TCWarning WarningsAndNonFatalErrors -> TCM ()

-- | The default 'InteractionOutputCallback' function prints certain
-- things to stdout (other things generate internal errors).

defaultInteractionOutputCallback :: InteractionOutputCallback
defaultInteractionOutputCallback = \case
  Resp_RunningInfo _ msg    -> do
    putDocTreeLn msg
    liftIO $ hFlush stdout
  Resp_HighlightingInfo {}  -> __IMPOSSIBLE__
  Resp_Status {}            -> __IMPOSSIBLE__
  Resp_JumpToError {}       -> __IMPOSSIBLE__
  Resp_InteractionPoints {} -> __IMPOSSIBLE__
  Resp_GiveAction {}        -> __IMPOSSIBLE__
  Resp_MakeCase {}          -> __IMPOSSIBLE__
  Resp_SolveAll {}          -> __IMPOSSIBLE__
  Resp_Mimer {}             -> __IMPOSSIBLE__
  Resp_DisplayInfo {}       -> __IMPOSSIBLE__
  Resp_ClearRunningInfo {}  -> __IMPOSSIBLE__
  Resp_ClearHighlighting {} -> __IMPOSSIBLE__
  Resp_DoneAborting {}      -> __IMPOSSIBLE__
  Resp_DoneExiting {}       -> __IMPOSSIBLE__

----------------------------------------------------------------------------------------------------
-- * Names for generated definitions
----------------------------------------------------------------------------------------------------

-- | Base name for patterns in telescopes
patternInTeleName :: String
patternInTeleName = ".patternInTele"

-- | Base name for extended lambda patterns
extendedLambdaName :: String
extendedLambdaName = ".extendedlambda"

-- | Check whether we have an definition from an extended lambda.
isExtendedLambdaName :: A.QName -> Bool
isExtendedLambdaName = (extendedLambdaName `List.isPrefixOf`) . prettyShow . nameConcrete . qnameName

-- | Name of absurdLambda definitions.
absurdLambdaName :: String
absurdLambdaName = ".absurdlambda"

-- | Check whether we have an definition from an absurd lambda.
isAbsurdLambdaName :: QName -> Bool
isAbsurdLambdaName = (absurdLambdaName ==) . prettyShow . qnameName

-- | Name for telescope (record) of generalized variables.
generalizeRecordName :: String
generalizeRecordName = ".GeneralizeTel"

-- | Name for the record constructor for the generalized variables.
generalizeConstructorName :: String
generalizeConstructorName = ".mkGeneralizeTel"

-- | Base name for generalized variable projections.
generalizedFieldName :: String
generalizedFieldName = ".generalizedField-"

-- | Check whether we have a generalized variable field.
getGeneralizedFieldName :: A.QName -> Maybe String
getGeneralizedFieldName = List.stripPrefix generalizedFieldName . prettyShow . nameConcrete . qnameName

----------------------------------------------------------------------------------------------------
-- * KillRange instances
----------------------------------------------------------------------------------------------------

instance KillRange Signature where
  killRange (Sig secs defs rews inst) = killRangeN Sig secs defs rews inst

instance KillRange InstanceTable where
  killRange (InstanceTable tree count) = killRangeN InstanceTable tree count

instance KillRange Sections where
  killRange = fmap killRange

instance KillRange Definitions where
  killRange = fmap killRange

instance KillRange GlobalRewriteRuleMap where
  killRange = fmap killRange

instance KillRange Section where
  killRange (Section tel) = killRangeN Section tel

instance KillRange InstanceInfo where
  killRange :: KillRangeT InstanceInfo
  killRange (InstanceInfo a b) = killRangeN InstanceInfo a b

instance KillRange Definition where
  killRange (Defn ai name t pols occs gpars displ mut compiled inst copy ma nc inj copat blk lang hasmetas def) =
    killRangeN Defn ai name t pols occs gpars displ mut compiled inst copy ma nc inj copat blk lang hasmetas def
    -- TODO clarify: Keep the range in the defName field?

instance KillRange NumGeneralizableArgs where
  killRange = id

instance KillRange GlobalRewriteRule where
  killRange (GlobalRewriteRule q gamma f es rhs t c top) =
    killRangeN GlobalRewriteRule q gamma f es rhs t c top

instance KillRange CompiledRepresentation where
  killRange = id


instance KillRange EtaEquality where
  killRange = id

instance KillRange System where
  killRange (System tel sys) = System (killRange tel) (killRange sys)

instance KillRange ExtLamInfo where
  killRange (ExtLamInfo m b sys) = killRangeN ExtLamInfo m b sys

instance KillRange FunctionFlag where
  killRange = id

instance KillRange CompKit where
  killRange = id

instance KillRange IsPathCons where
  killRange = id

instance KillRange ProjectionLikenessMissing where
  killRange = id

instance KillRange BuiltinSort where
  killRange = id

instance KillRange a => KillRange (IsWithFunction a) where
  killRange NoWithFunction = NoWithFunction
  killRange (WithFunction a) = WithFunction (killRange a)

instance KillRange Defn where
  killRange def =
    case def of
      Axiom a -> Axiom a
      DataOrRecSig n eta -> DataOrRecSig n (killRange eta)
      GeneralizableVar a -> GeneralizableVar a
      AbstractDefn{} -> __IMPOSSIBLE__ -- only returned by 'getConstInfo'!
      Function a b c d e f g h i j k l m n ->
        killRangeN Function a b c d e f g h i j k l m n
      Datatype a b c d e f g h i j k -> killRangeN Datatype a b c d e f g h i j k
      Record a b c d e f g h i j k l m n -> killRangeN Record a b c d e f g h i j k l m n
      Constructor a b c d e f g h i j k l -> killRangeN Constructor a b c d e f g h i j k l
      Primitive a b c d e f          -> killRangeN Primitive a b c d e f
      PrimitiveSort a b              -> killRangeN PrimitiveSort a b

instance KillRange MutualId where
  killRange = id

instance KillRange c => KillRange (FunctionInverse' c) where
  killRange NotInjective = NotInjective
  killRange (Inverse m)  = Inverse $ killRangeMap m

instance KillRange TermHead where
  killRange SortHead     = SortHead
  killRange PiHead       = PiHead
  killRange (ConsHead q) = ConsHead $ killRange q
  killRange h@VarHead{}  = h
  killRange UnknownHead  = UnknownHead

instance KillRange Projection where
  killRange (Projection a b c d e) = killRangeN Projection a b c d e

instance KillRange ProjLams where
  killRange = id

instance KillRange a => KillRange (Open a) where
  killRange = fmap killRange

instance KillRange DisplayForm where
  killRange (Display n es dt) = killRangeN Display n es dt

instance KillRange Polarity where
  killRange = id

instance KillRange IsForced where
  killRange = id

instance KillRange DoGeneralize where
  killRange = id

instance KillRange DisplayTerm where
  killRange dt =
    case dt of
      DWithApp dt dts es -> killRangeN DWithApp dt dts es
      DCon q ci dts      -> killRangeN DCon q ci dts
      DDef q dts         -> killRangeN DDef q dts
      DDot' v es         -> killRangeN DDot' v es
      DTerm' v es        -> killRangeN DTerm' v es

instance KillRange (Closure a) where
  killRange = id

----------------------------------------------------------------------------------------------------
-- NFData instances
----------------------------------------------------------------------------------------------------

instance NFData NumGeneralizableArgs where
  rnf NoGeneralizableArgs       = ()
  rnf (SomeGeneralizableArgs _) = ()

instance NFData TCErr where
  rnf (TypeError a b c)   = rnf a `seq` rnf b `seq` rnf c
  rnf (ParserError a)     = rnf a
  rnf (GenericException a)= rnf a
  rnf (IOException a b c) = rnf a `seq` rnf b `seq` rnf (c == c)
                            -- At the time of writing there is no
                            -- NFData instance for E.IOException.
  rnf (PatternErr a)      = rnf a

-- | This instance could be optimised, some things are guaranteed to
-- be forced.

instance NFData PreScopeState

-- | This instance could be optimised, some things are guaranteed to
-- be forced.

instance NFData PostNamesCheckpoints
instance NFData PostMetaState
instance NFData PostColdState
instance NFData PostScopeState
instance NFData TCState
instance NFData DisambiguatedName
instance NFData MutualBlock
instance NFData OpaqueBlock
instance NFData (BiMap RawTopLevelModuleName ModuleNameHash)
instance NFData PersistentTCState
instance NFData LoadedFileCache
instance NFData TypeCheckAction
instance NFData ModuleCheckMode
instance NFData ModuleInfo
instance NFData ForeignCode
instance NFData Interface
instance NFData a => NFData (Closure a)
instance NFData ProblemConstraint
instance NFData WhyCheckModality
instance NFData Constraint
instance NFData Signature
instance NFData InstanceTable
instance NFData Comparison
instance NFData CompareAs
instance NFData a => NFData (Open a)
instance NFData a => NFData (Judgement a)
instance NFData DoGeneralize
instance NFData GeneralizedValue
instance NFData MetaVariable
instance NFData Listener
instance NFData MetaInstantiation
instance NFData Instantiation
instance NFData RemoteMetaVariable
instance NFData Frozen
instance NFData PrincipalArgTypeMetas
instance NFData RunMetaOccursCheck
instance NFData MetaInfo
instance NFData InteractionPoint
instance NFData InteractionPoints
instance NFData Overapplied
instance NFData t => NFData (IPBoundary' t)
instance NFData IPClause
instance NFData DisplayForm
instance NFData DisplayTerm
instance NFData GlobalRewriteRule
instance NFData InstanceInfo
instance NFData LocalRewriteRuleMap
instance NFData Definition
instance NFData Polarity
instance NFData IsForced
instance NFData Projection
instance NFData ProjLams
instance NFData CompilerPragma
instance NFData System
instance NFData ExtLamInfo
instance NFData EtaEquality
instance NFData EtaProvenance
instance NFData FunctionFlag
instance NFData CompKit
instance NFData AxiomData
instance NFData DataOrRecSigData
instance NFData ProjectionLikenessMissing
instance NFData FunctionData
instance NFData IsPathCons
instance NFData DatatypeData
instance NFData RecordData
instance NFData ConstructorData
instance NFData PrimitiveData
instance NFData PrimitiveSortData
instance NFData Defn
instance NFData Simplification
instance NFData AllowedReduction
instance NFData ReduceDefs
instance NFData c => NFData (FunctionInverse' c)
instance NFData TermHead
instance NFData Call
instance NFData BuiltinSort
instance NFData pf => NFData (Builtin pf)
instance NFData HighlightingLevel
instance NFData HighlightingMethod
instance NFData TCContext
instance NFData ColdEnv
instance NFData ModalEnv
instance NFData TCEnv
instance NFData LetBinding
instance NFData UnquoteFlags
instance NFData AbstractMode
instance NFData ExpandHidden
instance NFData CandidateKind
instance NFData Candidate
instance NFData Warning
instance NFData RecordFieldWarning
instance NFData TCWarning
instance NFData CallInfo
instance NFData TerminationError
instance NFData SplitError
instance NFData NegativeUnification
instance NFData UnificationFailure
instance NFData UnquoteError
instance NFData TypeError
instance NFData WhyInvalidInstanceType
instance NFData ClashingName
instance NFData InvalidFileNameReason
instance NFData LHSOrPatSyn
instance NFData InductionAndEta
instance NFData SerialisableRewriteOrigin
instance NFData LocalRewriteInfo
instance NFData RewriteLHSNotNeutralReason
instance NFData IllegalRewriteRuleReason
instance NFData SmartWithOccursFailInfo
instance NFData IncorrectTypeForRewriteRelationReason
instance NFData GHCBackendError
instance NFData JSBackendError
instance NFData MissingTypeSignatureInfo
instance NFData WhyNotAHaskellType
instance NFData InteractionError
instance NFData IsAmbiguous
instance NFData CannotQuote
instance NFData ExecError
instance NFData ConstructorDisambiguationData
instance NFData Statistics
instance NFData UnusedImportsState
instance NFData OpenedModule
instance NFData IsAxiom

instance NFData SessionState where
  rnf (SessionState backends fileDict moduleToSourceId _interactionCallback) =
    rnf backends `seq` rnf fileDict `seq` rnf moduleToSourceId

instance NFData PrimFun where
  rnf (PrimFun a b c _fun) =
    rnf a `seq` rnf b `seq` rnf c

instance NFData TypeCheckingProblem where
  rnf = \case
    CheckExpr a b c ->
      rnf a `seq` rnf b `seq` rnf c
    CheckArgs a b c d e f _fun ->
      rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f
    CheckProjAppToKnownPrincipalArg a b c d e f g h i j k ->
      rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f
            `seq` rnf g `seq` rnf h `seq` rnf i `seq` rnf j `seq` rnf k
    CheckLambda a b c d ->
      rnf a `seq` rnf b `seq` rnf c `seq` rnf d
    DisambiguateConstructor a _fun ->
      rnf a
    DoQuoteTerm a b c ->
      rnf a `seq` rnf b `seq` rnf c
