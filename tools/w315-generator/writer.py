import os
import struct,sys
STRIDE=9; BOARD=218; REC=88
def load(fn):
    b=open(fn,"rb").read(); n=struct.unpack_from("<q",b,0)[0]; out=[]
    for i in range(n):
        o=8+REC*i; w=struct.unpack_from("<8Q",b,o); pt=b[o+64]; size,fuel=struct.unpack_from("<ii",b,o+68)
        c=w[0]|w[1]<<64|w[2]<<128|w[3]<<192; r=w[4]|w[5]<<64|w[6]<<128|w[7]<<192
        out.append((c,r,pt,size,fuel))
    return out
def gates_of(nodes,G):
    """walk preorder; returns (top_splits[(idx,pt)], gates[(start,size,may,red,bytes)])"""
    top=[];gates=[];i=0
    while i<len(nodes):
        c,r,pt,size,fuel=nodes[i]
        if size<=G:
            seq=bytes(n[2] for n in nodes[i:i+size]); gates.append((i,size,c|r,r,seq,max(n[4] for n in nodes[i:i+1])))
            i+=size
        else:
            top.append((i,pt)); i+=1
    return top,gates
def hexnat(x): return hex(x)
def tape(seq):
    nats=[]
    for k in range(0,len(seq),128):
        chunk=seq[k:k+128]; nats.append(int.from_bytes(chunk,"little"))
    return "#["+", ".join(hex(x) for x in nats)+"]"
def blank(p):
    v=0
    for t in range(BOARD):
        if not (109<=t<p): v|=1<<(STRIDE*t)
    return v
def engine(ns):
    L=open(os.environ.get("SIB","../../proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean")).read().split("\n")
    body=L[4:102]+L[106:427]   # lines 5..102 and 107..427 (1-indexed)
    txt="\n".join(body)
    txt=txt.replace("withSlice bytes len (fromBoard may red) 64 0","withSlice bytes len (fromBoard may red) FUEL 0")
    txt=txt.replace("verifyWith_sound _ #[] (actions_sound (getByte bytes) len) 64 (fromBoard may red) 0 h","verifyWith_sound _ #[] (actions_sound (getByte bytes) len) FUEL (fromBoard may red) 0 h")
    assert txt.count("FUEL")==2, txt.count("FUEL")
    return f"namespace {ns}\n"+txt.replace("FUEL","gateFuel")
def test_file(treefn,p,G,ngates):
    nodes=load(treefn); top,gates=gates_of(nodes,G)
    ns=f"OMA.W315GapTest{p}"
    out=["import Mathlib","",engine(ns).replace(f"namespace {ns}\n",f"namespace {ns}\nprivate def gateFuel : Nat := 128\n",1)]
    out.append(f"private def blankMask : Nat := {hex(blank(p))}")
    out.append(f"private def initial : State := erase (choose (choose ⟨blankMask, 0,0,0,0,0⟩ 108) {p}) 217")
    c,r,_,_,_=nodes[0]
    out.append(f"#eval decide (initial = fromBoard {hex(c|r)} {hex(r)})")
    for (start,size,may,red,seq,fuel) in gates[:ngates]:
        out.append(f"#eval (withSlice {tape(seq)} {size} (fromBoard {hex(may)} {hex(red)}) gateFuel 0, {size+1})")
    out.append(f"end {ns}")
    print(f"top splits {len(top)}, gates {len(gates)}, sizes {[g[1] for g in gates[:ngates]]}",file=sys.stderr)
    return "\n".join(out)
if __name__=="__main__":
    if sys.argv[1]=="test":
        open(sys.argv[5],"w").write(test_file(sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),6))
