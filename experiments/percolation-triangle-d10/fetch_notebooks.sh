#!/bin/bash
# Download the NoBLE notebooks of Fitzner and van der Hofstad into notebooks/ and check them against notebooks.sha256.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p notebooks
for f in SRW.nb General.nb Percolation.nb SRWCountData.nb SRWIntegralsData.nb; do
  [ -f "notebooks/$f" ] || curl -fsSL -o "notebooks/$f" "https://fitzner.nl/noble/mathematicaFiles/$f"
done
(cd notebooks && sha256sum -c ../notebooks.sha256)
