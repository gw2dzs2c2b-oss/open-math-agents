import json,sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import spec as S
OUT,PLAN,ROOT_STEP=sys.argv[1],sys.argv[2],sys.argv[3]
ROOT_SPEC=json.loads(sys.argv[4]); ROOT_SPEC["pre"]=[tuple(x) for x in ROOT_SPEC["pre"]]; ROOT_SPEC["post"]=[tuple(x) for x in ROOT_SPEC["post"]]
ROOT_PARENT_RED=ROOT_STEP.rsplit(".",1)[0]
os.makedirs(OUT+"/reductions",exist_ok=True)
u=lambda s:s.replace(".","_")
P=json.load(open(PLAN))
def norm(t):
    t["assume"]=[(int(a),c) for a,c in t["assume"]]
    for c in t.get("cases",[]): norm(c)
norm(P)
manifest=[]
def sp_with(extra):
    s=dict(ROOT_SPEC); s["post"]=list(ROOT_SPEC["post"])+list(extra); return s
def reduction(step,parent_red,node,wave):
    red=step+".R1"; ns="OMA.R_"+u(red); m=len(node["assume"]); cases=node["cases"]
    L=[f"import OMAReductions.R_{u(parent_red)}","",f"-- Reduction {red} of step {step}","-- Credit: @gw2dzs2c2b-oss","",
       "/-!","Case split on the colours of the positions where a search with unit propagation first branches;",
       "each hypothesis is the step with the colours of one or two more positions fixed.","-/","",f"namespace {ns}",""]
    for k,c in enumerate(cases): L.append(f"def H{k+1} : Prop :=\n  "+S.stmt(sp_with(c["assume"]))+"\n")
    names=" → ".join(f"H{k+1}" for k in range(len(cases)))
    L.append(f"theorem main : {names} → OMA.R_{u(parent_red)}.{step.rsplit('.',1)[1]} := by")
    base=S.intro_names(sp_with(node["assume"]))
    L.append("  intro "+" ".join(f"h{k+1}" for k in range(len(cases)))+" "+" ".join(base))
    newa=[c["assume"][m:] for c in cases]
    def emit(prefix,depth,ind):
        cand=[k for k,a in enumerate(newa) if a[:len(prefix)]==prefix]
        exact=[k for k in cand if len(newa[k])==len(prefix)]
        if exact:
            k=exact[0]; return [ind+" ".join(["exact",f"h{k+1}"]+base+[f"x{j}" for j in range(len(prefix))])]
        x=newa[cand[0]][len(prefix)][0]
        out=[ind+f"cases x{depth} : r (Fin.ofNat 217 {x})"]
        for c in ("B","R"):
            sub=emit(prefix+[(x,c)],depth+1,ind+"  "); out.append(ind+"· "+sub[0].strip()); out+=sub[1:]
        return out
    L+=emit([],0,"  "); L+=["",f"end {ns}",""]
    open(f"{OUT}/reductions/{red}.lean","w").write("\n".join(L))
    manifest.append({"kind":"reduction","id":red,"wave":wave,"parent":step})
    for k,c in enumerate(cases):
        child=red+f".H{k+1}"
        if c["leaf"]: manifest.append({"kind":"proof","id":child,"wave":wave+1,"parent_red":red,"assume":c["assume"],"size":c["size"]})
        else: reduction(child,red,c,wave+1)
if P["leaf"]:
    manifest.append({"kind":"proof","id":ROOT_STEP,"wave":1,"parent_red":ROOT_PARENT_RED,"assume":[],"size":P["size"]})
else:
    reduction(ROOT_STEP,ROOT_PARENT_RED,P,1)
json.dump({"root":ROOT_STEP,"spec":ROOT_SPEC,"items":manifest},open(OUT+"/manifest.json","w"),indent=1)
print(sum(m["kind"]=="reduction" for m in manifest),"reductions",sum(m["kind"]=="proof" for m in manifest),"proofs")
