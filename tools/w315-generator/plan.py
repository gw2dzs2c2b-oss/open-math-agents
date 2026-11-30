import struct,sys,json
R=88; LIMIT=int(sys.argv[2]) if len(sys.argv)>2 else 90000
b=open(sys.argv[1],"rb").read(); n=struct.unpack_from("<q",b,0)[0]
def node(i):
    o=8+R*i; pt=b[o+64]; size,fuel,asz=struct.unpack_from("<iii",b,o+68); return pt,size,asz
def kids(i):
    pt,size,asz=node(i); bs=size-1-asz
    return pt,(i+1 if asz>0 else None,asz),(i+1+asz if bs>0 else None,bs)
def plan(i,assume):
    """returns dict: leaf or reduction with cases"""
    pt,size,asz=node(i)
    if size<=LIMIT: return {"leaf":True,"assume":assume,"size":size}
    x,(ci,cs),(ei,es)=kids(i)
    cases=[]
    for (child,csz,col) in ((ci,cs,"R"),(ei,es,"B")):
        a1=assume+[(x,col)]
        if child is not None and csz>LIMIT:
            y,(c2,s2),(e2,t2)=kids(child)
            for (gc,gs,col2) in ((c2,s2,"R"),(e2,t2,"B")):
                cases.append((gc,gs,a1+[(y,col2)]))
        else:
            cases.append((child,csz,a1))
    out=[]
    for (ci_,cs_,a) in cases:
        if ci_ is None: out.append({"leaf":True,"assume":a,"size":0})
        else: out.append(plan(ci_,a))
    return {"leaf":False,"assume":assume,"split":[x],"cases":out,"size":size}
P=plan(0,[])
def stats(t,d=0):
    if t["leaf"]: return (1,0,d,[t["size"]])
    L=0;Rd=1;D=d;S=[]
    for c in t["cases"]:
        l,r,dd,s=stats(c,d+1); L+=l;Rd+=r;D=max(D,dd);S+=s
    return (L,Rd,D,S)
l,r,d,s=stats(P)
print(f"leaves={l} reductions={r} depth(waves)={d} max_leaf={max(s)} min_leaf={min(s)} zero_leaves={s.count(0)}")
json.dump(P,open(sys.argv[1]+".plan.json","w"))
