#!/usr/bin/env bash
set -eu
ulimit -c 0
# WSL pipes core dumps to a host service. Keep certificate pages out of a dump
# even when the system's pipe handler ignores RLIMIT_CORE.
if test -w /proc/self/coredump_filter; then
    printf '0\n' > /proc/self/coredump_filter
fi
src=$(cd "$(dirname "$0")" && pwd)
dst=${CASE4_BUILD:-/tmp/lts723-case4/kernelparts}
idx=${CASE4_INDEX:-/tmp/lts723-case4/kindex}
lean=${CASE4_LEAN:-/tmp/lts-h1-lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
bvs=${CASE4_BVS:-/tmp/lts723-case4/native-trust/addons/bvs/.lake/build/lib/lean}
mkdir -p "$dst"
export LEAN_PATH="$dst:$bvs${LEAN_PATH:+:$LEAN_PATH}"
export CASE4_LEAN="$lean"
cd "$dst"
case "$1" in
    tables)
        cp "$src/CaseFourPacked.lean" .
        "$lean" -o CaseFourPacked.olean CaseFourPacked.lean
        python3 "$src/case4_kernel_parts.py" "$idx" . tables
        export lean
        ls CaseFourTable[0-9]*.lean | xargs -P 4 -n 1 bash -ec '"$lean" -M1500 -o "${1%.lean}.olean" "$1"' _
        "$lean" -M1500 -o CaseFourEarlyTable.olean CaseFourEarlyTable.lean
        "$lean" -M1800 -o CaseFourTable.olean CaseFourTable.lean
        ;;
    dispatch)
        python3 "$src/case4_kernel_parts.py" "$idx" . dispatch
        "$lean" -M1500 -o CaseFourEarlyTable.olean CaseFourEarlyTable.lean
        ;;
    geometry|parent)
        phase="$1"
        shift
        math=${CASE4_FC:-/tmp/lts-h1-lean/fc}
        for dep in "$math"/.lake/packages/*/.lake/build/lib/lean "$math"/.lake/build/lib/lean; do
            LEAN_PATH="$LEAN_PATH:$dep"
        done
        export LEAN_PATH="$LEAN_PATH:${CASE4_GEOMETRY_PATH:-/tmp/lts723-case4}"
        if test "$phase" = parent; then
            exec python3 "$src/case4_catalog_parent.py" "$1" "$dst" "$lean"
        fi
        for mod in "$@"; do
            if test -f "$src/$mod.lean"; then cp "$src/$mod.lean" .; fi
            "$lean" -j 1 -M${CASE4_GEOM_MB:-5500} -o "$mod.olean" "$mod.lean"
        done
        ;;
    part)
        shift
        name=$(python3 "$src/case4_kernel_parts.py" "$idx" . part "$@")
        /usr/bin/time -f '%e seconds %M KiB' "$lean" -j 1 -M2100 -s 262144 -o "$name.olean" "$name.lean"
        ;;
    shard)
        shift
        python3 "$src/case4_kernel_shard.py" "$idx" "${CASE4_MANIFEST:-/tmp/lts723-case4/shards/parts.tsv}" . "$@"
        ;;
    *) exit 2 ;;
esac
