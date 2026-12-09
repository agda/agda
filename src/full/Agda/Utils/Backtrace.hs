{-# LANGUAGE CPP #-}

{-# OPTIONS_GHC -Wunused-imports #-}

{-| Support for GHC's exception backtrace mechanisms.

Building Agda with the @debug-backtraces@ Cabal flag enables the collection
and printing of backtraces for internal errors (@__IMPOSSIBLE__@) and for
uncaught exceptions.  Unlike the manually threaded @HasCallStack@
constraints, these backtraces are derived from GHC's info-table provenance
(IPE), which is emitted when compiling with @-finfo-table-map@.

The flag only has an effect when Agda is built with GHC 9.10 or later, which
introduced exception backtraces.  For symbols originating in @base@ and the
other boot libraries to be resolved, those have to be compiled with
info-table provenance as well (e.g. by using a GHC built with the @+ipe@
flavour).
-}

module Agda.Utils.Backtrace
  ( configureBacktraces
  , displayExceptionWithBacktraces
  ) where

import qualified Control.Exception as E

#if defined(DEBUG_BACKTRACES) && MIN_VERSION_base(4,20,0)
import Control.Exception.Backtrace
  ( BacktraceMechanism(IPEBacktrace)
  , setBacktraceMechanismState
  )
#endif

#if defined(DEBUG_BACKTRACES) && MIN_VERSION_base(4,21,0) && !MIN_VERSION_base(4,22,0)
import Control.Exception.Context ( displayExceptionContext )
#endif

-- | Enable collection of exception backtraces.
--
-- This is a no-op unless Agda was built with the @debug-backtraces@ Cabal
-- flag on a GHC that supports exception backtraces (GHC 9.10 / @base@ 4.20
-- or later).
configureBacktraces :: IO ()
#if defined(DEBUG_BACKTRACES) && MIN_VERSION_base(4,20,0)
configureBacktraces = setBacktraceMechanismState IPEBacktrace True
#else
configureBacktraces = return ()
#endif

-- | Render an exception, including any backtrace information attached to it.
--
-- Without the @debug-backtraces@ flag this is just
-- 'Control.Exception.displayException'.
displayExceptionWithBacktraces :: E.SomeException -> String
#if defined(DEBUG_BACKTRACES) && MIN_VERSION_base(4,22,0)
displayExceptionWithBacktraces = E.displayExceptionWithInfo
#elif defined(DEBUG_BACKTRACES) && MIN_VERSION_base(4,21,0)
-- base-4.21 dropped the exception context from 'displayException' but does
-- not yet provide 'displayExceptionWithInfo', so append it by hand.
displayExceptionWithBacktraces e =
  E.displayException e ++ "\n" ++
  displayExceptionContext (E.someExceptionContext e)
#else
-- base-4.20 already includes the exception context in 'displayException',
-- and older versions have no context to display.
displayExceptionWithBacktraces = E.displayException
#endif
