import os
import json,collections
V=os.path.dirname(os.path.abspath(__file__))
W=collections.defaultdict(list)
for p in (109,110,111):
    for m in json.load(open(f"{V}/stage{p}/manifest.json")):
        W[m["wave"]].append(("reduction" if m["kind"]=="reduction" else "proof",m["id"]))
out=[]
for w in sorted(W):
    items=sorted(W[w],key=lambda x:(x[0]!="reduction",x[1]))
    out.append(f"Wave {w}:  ({len(items)} files, {sum(1 for k,_ in items if k=='reduction')} reductions)")
    out+= [f"  {k} {i}" for k,i in items]
open(f"{V}/wavelist_109_111.txt","w").write("\n".join(out)+"\n")
print("\n".join(l for l in out if l.startswith("Wave")))
