#!/bin/sh
# Mathlib: `lake exe cache get` en esta carpeta, o MATHLIB_DIR apuntando a otro proyecto Lake.
set -eu
directorio=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
entorno=${MATHLIB_DIR:-$directorio}
revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
if [ "$(git -C "$entorno/.lake/packages/mathlib" rev-parse HEAD)" != "$revision" ]; then
  echo "Esta prueba se verificó con Mathlib $revision." >&2
  exit 1
fi
python3 "$directorio/verificar.py"
python3 "$directorio/auditoria.py"
sh "$directorio/construir.sh"
