#!/bin/sh
# Run with "lake env sh recheck.sh" from a pristine checkout after fetching mathlib.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
for m in Bulk Edge Limits Sparse Restore Projection Isolate Algebraic Exact Local Transport Returns ReturnCone Rigidity Transfer InteriorShape Leakage EnvelopeReal Witness98 Price OuterNat OuterSound Large LargeSound Tensor TensorSound Tree;do
 echo "$m"
 case "$m" in
  OuterNat|Large|Tensor)
   if [ "${FAST:-0}" = 1 ];then
     lean -o "$tmp/$m.olean" -c "$tmp/$m.c" "$m.lean"
     leanc -DLEAN_EXPORTING -O3 -shared -fPIC "$tmp/$m.c" -o "$tmp/$m.so"
   else
     lean -o "$tmp/$m.olean" "$m.lean"
   fi
   continue;;
  *) lean -o "$tmp/$m.olean" "$m.lean";;
 esac
 if [ "$m" = Bulk ]; then file=Check.lean; a=axioms.txt;else
   file=Check$m.lean; a=axioms-$(printf %s "$m"|tr '[:upper:]' '[:lower:]').txt
 fi
 cat "$a" >>"$tmp/expected"
 grep '^import ' "$file" >>"$tmp/imports"
 grep '^#print axioms' "$file" >>"$tmp/prints"
done
cat "$tmp/imports" "$tmp/prints" >"$tmp/Standard.lean"
lean "$tmp/Standard.lean" >"$tmp/log"
diff -u "$tmp/expected" "$tmp/log"
cat "$tmp/log"
if [ "${STANDARD_ONLY:-0}" = 1 ];then exit 0;fi
for m in OuterRun OuterReal LargeRun LargeReal TensorRun Exterior;do
 case "$m" in OuterRun) lib=OuterNat;; LargeRun) lib=Large;; TensorRun|Exterior) lib=Tensor;; *) lib=none;; esac
 if [ "${FAST:-0}" = 1 ] && [ "$lib" != none ];then
   lean --plugin="$tmp/$lib.so" -o "$tmp/$m.olean" "$m.lean"
 else
   lean -o "$tmp/$m.olean" "$m.lean"
 fi
done > "$tmp/native"
cat "$tmp/native"
diff -u native-axioms.txt "$tmp/native"
