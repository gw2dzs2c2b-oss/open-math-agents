import json,sys,os,subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
_argv=sys.argv; sys.argv=["writer.py"]
exec(open(HERE+"/writer.py").read().split('if __name__')[0])
sys.argv=_argv
import spec as S
G=1500; OUT=sys.argv[1]; which=sys.argv[2]
M=json.load(open(OUT+"/manifest.json")); ROOT=M["root"]; RS=M["spec"]; RS["pre"]=[tuple(x) for x in RS["pre"]]; RS["post"]=[tuple(x) for x in RS["post"]]
u=lambda s:s.replace(".","_")
def make(m):
    sid=m["id"]; sp=dict(RS); sp["post"]=list(RS["post"])+[(int(x),c) for x,c in m["assume"]]
    tb=f"{OUT}/tree_{u(sid)}.bin"
    r=subprocess.run([HERE+"/gen3",str(sp["p"]),tb]+S.gen_args(sp),capture_output=True,text=True); info=r.stderr.strip()
    nodes=load(tb); top,gates=gates_of(nodes,G)
    suffix=sid[len(ROOT)+1:] if sid!=ROOT else "root"
    ns=f"OMA.W315_{u(ROOT.split('Green14.W_3_15.',1)[1])}_{u(suffix)}"
    L=[f"import OMAReductions.R_{u(m['parent_red'])}","import Mathlib","",f"-- Step {sid}","-- Credit: @gw2dzs2c2b-oss","",
       "/-!","Certificate for one case of W(3,15) = 218 (Ahmed, Kullmann and Snevily).",
       "The checking engine (State, choose/erase, verifyWith and their soundness lemmas) is reused unchanged",
       "from the merged proof proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean; only the initial state,",
       "the search tape and the statement wrapper are new. The tape was produced by a unit-propagation",
       f"search ({len(nodes)} branch nodes) and is split into {len(gates)} independently checked gates.","-/",""]
    L.append(engine(ns).replace(f"namespace {ns}\n",f"namespace {ns}\nprivate def gateFuel : Nat := 128\n",1))
    L.append(f"\nprivate def blankMask : Nat := {hex(blank(sp['p']))}\n")
    L.append(f"private def initial : State := {S.initial_expr(sp)}\n")
    for k,(start,size,may,red,seq,fuel) in enumerate(gates):
        L.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 12000 in\nprivate def gate{k} : Gate :=\n  gateOfSlice {start} {start+size+1} {hex(may)} {hex(red)} {tape(seq)} {size} (by decide +kernel)\n")
    vals=[i|(pt<<20) for i,pt in sorted(top)]; nats=[]
    for k in range(0,len(vals),64):
        v=0
        for j,x in enumerate(vals[k:k+64]): v|=x<<(28*j)
        nats.append(v)
    L.append("private def gates : Array Gate := #["+", ".join(f"gate{k}" for k in range(len(gates)))+"]\n")
    L.append("private def instructions : Array Nat :=\n  #["+", ".join(hex(x) for x in nats)+"]\n")
    L.append(f"private def top := actions (sparseWord instructions {len(vals)}) {len(nodes)+1}\n")
    L.append("set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\nprivate theorem checked : verifyWith top gates initial 512 0 ≠ 0 := by decide +kernel\n")
    L.append(f"private theorem closedLeaf : Closed initial :=\n  verifyWith_sound top gates (actions_sound (sparseWord instructions {len(vals)}) {len(nodes)+1})\n    512 initial 0 checked\n")
    L.append(S.wrapper(sp))
    L.append(f"end {ns}\n")
    L.append(f"theorem OMA.solution : OMA.R_{u(m['parent_red'])}.{sid.rsplit('.',1)[1]} := {ns}.solve\n")
    os.makedirs(OUT+"/proofs",exist_ok=True)
    open(f"{OUT}/proofs/{sid}.lean","w").write("\n".join(L)); os.remove(tb)
    return info,len(nodes),len(gates)
for m in M["items"]:
    if m["kind"]=="proof" and (which=="all" or m["id"]==which): print(m["id"], make(m), flush=True)
