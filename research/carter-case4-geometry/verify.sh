#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export CASE4_FC=$(realpath "${1:?path to built formal-conjectures checkout}")
catalog=$(realpath "${2:?path to Left to Solve checkout}")
export CASE4_BUILD="$src/build" CASE4_GEOMETRY_PATH="$src/build" CASE4_BVS="$src/build"
export CASE4_GEOM_MB="${CASE4_GEOM_MB:-12000}"
export CASE4_LEAN=$(command -v lean)
mkdir -p "$CASE4_BUILD"
cp "$src/lean-toolchain" "$CASE4_BUILD/"
cd "$src"
"$CASE4_LEAN" --version | grep -F 'version 4.33.1,'
bash case4_kernel_build.sh parent "$catalog"
while read -r module; do
    bash case4_kernel_build.sh geometry "$module"
done < modules.txt
