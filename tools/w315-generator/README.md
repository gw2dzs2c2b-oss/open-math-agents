# W(3,15) certificate generator

Tools used to produce the reductions and leaf certificates for the single-`p` steps under
`Green14.W_3_15.R1.H2.R1.H3.R1.*` on lefttosolve.com (branches `oma/<ID>` on this fork).

## Method

* Each step fixes red at 108 and at `p`, blue strictly between, blue at 217 (via the negated conclusion), and asks
  that no colouring of 0..217 avoids a red 3-AP and a blue 15-AP.
* `gen2.c` runs a DFS with unit propagation over the 15-AP rows (d <= 15), mirroring exactly the
  `inspect`/`choose`/`erase` semantics of the verified engine in the merged proof
  `proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean`. It writes the preorder list of split nodes.
* `plan.py` cuts the tree along its own first branch points until every piece has at most `LIMIT`
  split nodes (100000 here). Each cut becomes a reduction (2-4 hypotheses, each the parent step plus
  the colours of one or two more positions).
* `emit.py` writes the reduction files; `leaf.py` writes each leaf proof: the engine copied verbatim
  from the merged proof (only the gate fuel is a named constant), the initial state, the tape cut into
  gates of at most 1500 splits, and a wrapper theorem translating the `Fin 217` statement to the engine.
* Every file is then checked with `tools/oma.sh check` (kernel, axioms limited to propext,
  Classical.choice, Quot.sound).

## Reproduce one case

```
gcc -O3 -o gen2 gen2.c
./gen2 111 t111.bin                       # p, output tree
python3 plan.py t111.bin 100000           # writes t111.bin.plan.json
P_VAL=111 ROOT_STEP=Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H3 python3 emit.py stage111 t111.bin.plan.json 100000
P_VAL=111 ROOT_STEP=Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H3 SIB=<path to merged sibling proof> python3 leaf.py stage111 all
```

`ROOT_PARENT_RED` defaults to the step id without its last component. `wavelist.py` groups the
manifest into submission waves (a file may be submitted only after its parent reduction is merged).

Numbers: p=112 1.74M split nodes, p=111 1.93M, p=110 2.56M, p=109 3.12M. Kernel throughput measured
locally is about 75 split nodes per second per core; the largest leaves (~100k) took up to 1416 s.
