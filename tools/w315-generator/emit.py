import json,sys,os,subprocess,struct
sys.argv_saved=sys.argv; sys.argv=["writer.py"]
exec(open("writer.py").read().split('if __name__')[0])
import os
P_VAL=int(os.environ["P_VAL"]); ROOT_STEP=os.environ["ROOT_STEP"]; ROOT_PARENT_RED=os.environ.get("ROOT_PARENT_RED",ROOT_STEP.rsplit(".",1)[0])
OUT=sys.argv_saved[1]; PLAN=json.load(open(sys.argv_saved[2]))
def norm(t):
    t["assume"]=[(int(a),c) for a,c in t["assume"]]
    for c in t.get("cases",[]): norm(c)
norm(PLAN); LIMIT=int(sys.argv_saved[3])
os.makedirs(OUT+"/reductions",exist_ok=True); os.makedirs(OUT+"/proofs",exist_ok=True)
u=lambda s:s.replace(".","_")
def col(c): return "true" if c=="R" else "false"
def stmt(assume,indent="  "):
    s=f"""∀ r : Fin 217 → Bool,
    r 108 = true → r (Fin.ofNat 217 {P_VAL}) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < {P_VAL} → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
"""
    for (x,c) in assume: s+=f"    r (Fin.ofNat 217 {x}) = {col(c)} →\n"
    s+="""    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false"""
    return s
manifest=[]
def reduction(step,parent_red,node,wave):
    red=step+".R1"; ns="OMA.R_"+u(red)
    m=len(node["assume"]); cases=node["cases"]
    lines=[f"import OMAReductions.R_{u(parent_red)}","",f"-- Reduction {red} of step {step}","-- Credit: @gw2dzs2c2b-oss","",
      "/-!",f"Case split on the colours of the positions where a search with unit propagation first branches;",
      "each hypothesis is the step with the colours of one or two more positions fixed.","-/","",f"namespace {ns}",""]
    for k,c in enumerate(cases):
        lines.append(f"def H{k+1} : Prop :=\n  "+stmt(c["assume"]).replace("\n","\n",)+"\n")
    names=" → ".join(f"H{k+1}" for k in range(len(cases)))
    pre=" ".join(f"a{j}" for j in range(m))
    lines.append(f"theorem main : {names} → OMA.R_{u(parent_red)}.{step.rsplit('.',1)[1]} := by")
    hs=" ".join(f"h{k+1}" for k in range(len(cases)))
    lines.append(f"  intro {hs} r e108 ep egap ered eblue {pre}".rstrip())
    # build decision tree over new assumptions
    newa=[c["assume"][m:] for c in cases]
    def emit(prefix_assume, depth, ind):
        cand=[k for k,a in enumerate(newa) if a[:len(prefix_assume)]==prefix_assume]
        exact=[k for k in cand if len(newa[k])==len(prefix_assume)]
        if exact:
            k=exact[0]; hv=" ".join(f"x{j}" for j in range(len(prefix_assume)))
            return [ind+" ".join(w for w in f"exact h{k+1} r e108 ep egap ered eblue {pre} {hv}".split())]
        x=newa[cand[0]][len(prefix_assume)][0]
        out=[ind+f"cases x{depth} : r (Fin.ofNat 217 {x})"]
        for c in ("B","R"):
            sub=emit(prefix_assume+[(x,c)],depth+1,ind+"  ")
            out.append(ind+"· "+sub[0].strip()); out+=sub[1:]
        return out
    lines+=emit([],0,"  ")
    lines+=["",f"end {ns}",""]
    open(f"{OUT}/reductions/{red}.lean","w").write("\n".join(lines))
    manifest.append({"kind":"reduction","id":red,"wave":wave,"parent":step})
    for k,c in enumerate(cases):
        child=red+f".H{k+1}"
        if c["leaf"]: manifest.append({"kind":"proof","id":child,"wave":wave+1,"parent_red":red,"assume":c["assume"],"size":c["size"]})
        else: reduction(child,red,c,wave+1)
reduction(ROOT_STEP,ROOT_PARENT_RED,PLAN,1)
json.dump(manifest,open(OUT+"/manifest.json","w"),indent=1)
print(len([m for m in manifest if m["kind"]=="reduction"]),"reductions",len([m for m in manifest if m["kind"]=="proof"]),"proofs")
