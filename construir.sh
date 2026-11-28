#!/bin/sh
# Compila todos los modulos Lean a .build en orden de dependencia. Falla en el primer error.
set -e
D="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$D/.build"
cd "${MATHLIB_DIR:-$D}"
lake env sh -c '
D="$1"; cd "$D"; export LEAN_PATH="$LEAN_PATH:$D/.build"
for m in LuschnyBoustro LuschnySeries LuschnyTail LuschnyEvenCert LuschnyOdd LuschnyInitial LuschnyFinal LuschnyLink1 LuschnyLink2 LuschnyLink3 LuschnyOddLink LuschnyGlue LuschnyInstance LuschnyIntegral LuschnySeams LuschnySeamD LuschnyChain LuschnyConcrete LuschnyMain; do
  echo "== $m"
  lean -R "$D" -o "$D/.build/$m.olean" "$D/$m.lean" || { echo "FALLO en $m"; exit 1; }
done' sh "$D"
