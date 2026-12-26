CABAL=cabal

CABAL_VERSION := $(shell $(CABAL) --numeric-version 2> /dev/null | cut -d. -f1-2)

CABAL_BUILD_CMD=build
CABAL_CLEAN_CMD=clean
CABAL_HADDOCK_CMD=haddock
CABAL_INSTALL_CMD=install
