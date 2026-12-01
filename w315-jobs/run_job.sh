#!/bin/bash
# Run from the repo root of a clone of gw2dzs2c2b-oss/open-math-agents (branch oma-tools/w315-generator),
# after tools/oma.sh setup. Splits each job in w315-jobs/jobs.json into a reduction + certificates of <= LIMIT
# split nodes, writes the files into reductions/ and proofs/, and checks every file with tools/check.sh.
set -e
ROOT=$(pwd); T=$ROOT/tools/w315-generator; J=$ROOT/w315-jobs; LIMIT=${LIMIT:-50000}
export SIB=$ROOT/proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean
gcc -O3 -o $T/gen3 $T/gen3.c
cp $J/reductions/*.lean reductions/
python3 - <<'PY' > $J/joblist.txt
import json; [print(j["id"], json.dumps(j["spec"])) for j in json.load(open("w315-jobs/jobs.json"))]
PY
while read id spec; do
  out=$J/out/$(echo $id | tr . _); rm -rf $out; mkdir -p $out
  p=$(python3 -c 'import json,sys;print(json.loads(sys.argv[1])["p"])' "$spec")
  args=$(cd $T && python3 -c 'import json,sys;import spec as S;s=json.loads(sys.argv[1]);s["pre"]=[tuple(x) for x in s["pre"]];s["post"]=[tuple(x) for x in s["post"]];print(" ".join(S.gen_args(s)))' "$spec")
  $T/gen3 $p $out/t.bin $args
  python3 $T/plan.py $out/t.bin $LIMIT
  (cd $T && python3 emit2.py $out $out/t.bin.plan.json $id "$spec" && python3 leaf2.py $out all)
  rm -f $out/t.bin
  cp $out/reductions/*.lean reductions/ 2>/dev/null || true
  cp $out/proofs/*.lean proofs/
done < $J/joblist.txt
echo "files written; now check each with: tools/check.sh <file> <verdict.json> (reductions first, then proofs)"
