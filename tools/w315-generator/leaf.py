import json,sys,os,subprocess
sys.argv_saved=sys.argv; sys.argv=["writer.py"]
exec(open("writer.py").read().split('if __name__')[0])
P_VAL=int(os.environ['P_VAL']); ROOT_STEP=os.environ['ROOT_STEP']; G=1500
OUT=sys.argv_saved[1]; man=json.load(open(OUT+"/manifest.json"))
which=sys.argv_saved[2]
u=lambda s:s.replace(".","_")
WRAP=open("wrapper.lean.tmpl").read()
def make(m):
    sid=m["id"]; A=[(int(x),c) for x,c in m["assume"]]
    args=[f"{x}{c}" for x,c in A]
    tb=f"{OUT}/tree_{sid}.bin"
    r=subprocess.run(["./gen2",str(P_VAL),tb]+args,capture_output=True,text=True); info=r.stderr.strip()
    nodes=load(tb); top,gates=gates_of(nodes,G)
    ns=f"OMA.W315P{P_VAL}_"+u(sid[len(ROOT_STEP)+1:])
    L=[f"import OMAReductions.R_{u(m['parent_red'])}","import Mathlib","",
       f"-- Step {sid}","-- Credit: @gw2dzs2c2b-oss","",
       "/-!",f"Certificate for one case of the `p = {P_VAL}` branch of W(3,15) = 218 (Ahmed, Kullmann and Snevily).",
       "The checking engine (State, choose/erase, verifyWith and their soundness lemmas) is reused unchanged",
       "from the merged proof proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean; only the initial state,",
       "the search tape and the statement wrapper are new. The tape was produced by a unit-propagation",
       f"search ({len(nodes)} branch nodes) and is split into {len(gates)} independently checked gates.","-/",""]
    L.append(engine(ns).replace(f"namespace {ns}\n",f"namespace {ns}\nprivate def gateFuel : Nat := 128\n",1))
    L.append(f"\nprivate def blankMask : Nat := {hex(blank(P_VAL))}\n")
    L.append(f"private def initial0 : State := erase (choose (choose ⟨blankMask, 0,0,0,0,0⟩ 108) {P_VAL}) 217\n")
    expr="initial0"
    for x,c in A: expr=f"(choose {expr} {x})" if c=="R" else f"(erase {expr} {x})"
    L.append(f"private def initial : State := {expr}\n")
    for k,(start,size,may,red,seq,fuel) in enumerate(gates):
        L.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def gate{k} : Gate :=\n  gateOfSlice {start} {start+size+1} {hex(may)} {hex(red)} {tape(seq)} {size} (by decide +kernel)\n")
    # sparse top table
    ents=sorted(top); vals=[i|(pt<<20) for i,pt in ents]
    nats=[]
    for k in range(0,len(vals),64):
        v=0
        for j,x in enumerate(vals[k:k+64]): v|=x<<(28*j)
        nats.append(v)
    L.append("private def gates : Array Gate := #["+", ".join(f"gate{k}" for k in range(len(gates)))+"]\n")
    L.append("private def instructions : Array Nat :=\n  #["+", ".join(hex(x) for x in nats)+"]\n")
    L.append(f"private def top := actions (sparseWord instructions {len(vals)}) {len(nodes)+1}\n")
    L.append(f"set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\nprivate theorem checked : verifyWith top gates initial 512 0 ≠ 0 := by decide +kernel\n")
    L.append("private theorem closedLeaf : Closed initial :=\n  verifyWith_sound top gates (actions_sound (sparseWord instructions "+str(len(vals))+") "+str(len(nodes)+1)+")\n    512 initial 0 checked\n")
    # wrapper: extend with assumptions
    w=WRAP.replace("PP",str(P_VAL))
    asm_params="".join(f"\n    (a{j} : r (Fin.ofNat 217 {x}) = {'true' if c=='R' else 'false'})" for j,(x,c) in enumerate(A))
    w=w.replace("      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :","      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)"+asm_params+" :",1)
    chain="(erase_compatible (choose_compatible (choose_compatible blank red h108c) red hpc) h217)"
    extra=""
    for j,(x,c) in enumerate(A):
        if c=="R":
            extra+=f"  have s{j} : HasRed c {x} := ⟨by decide, by rw [cval _ (by decide)]; exact a{j}⟩\n"
            chain=f"(choose_compatible {chain} red s{j})"
        else:
            extra+=f"  have s{j} : ¬ HasRed c {x} := fun h => by\n    have h2 := h.2\n    rw [cval _ (by decide), a{j}] at h2\n    exact Bool.false_ne_true h2\n"
            chain=f"(erase_compatible {chain} s{j})"
    tail="""  exact closedInitial c red blue
    (erase_compatible (choose_compatible (choose_compatible blank red h108c) red hpc) h217)"""
    assert tail in w
    w=w.replace(tail,extra+f"  exact closedInitial c red blue\n    {chain}")
    L.append(w)
    L.append(f"\nend {ns}\n")
    L.append(f"theorem OMA.solution : OMA.R_{u(m['parent_red'])}.{sid.rsplit('.',1)[1]} := {ns}.solve\n")
    os.makedirs(OUT+"/proofs",exist_ok=True)
    open(f"{OUT}/proofs/{sid}.lean","w").write("\n".join(L))
    os.remove(tb)
    return info,len(nodes),len(gates)
for m in man:
    if m["kind"]=="proof" and (which=="all" or m["id"]==which):
        print(m["id"][len(ROOT_STEP)+1:], make(m), flush=True)
