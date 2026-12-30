"""Reproduce the direct sums for the rounded bound using exact arithmetic.
Usage from the Lean project:  python3 -B tools/maximum/interval/gendirect.py ../Upper/sums.jsonl.gz
"""
from genface import head, words_str, pack, grid, rat, Q, Path, gzip, json, sys

def encode(rows,m):
    points=[(0,0,0),(m,0,0),(0,-m,m),(0,0,m)]
    ids={q:i for i,q in enumerate(points)}
    coeff=[0]*4
    words=[]
    for a,b,c,d,e,f,w in rows:
        pts=[(a+j*d,b+j*e,c+j*f) for j in range(4)]
        if w<0:w=-w;pts=pts[::-1]
        z=0
        for j,q in enumerate(pts):
            if q not in ids:
                ids[q]=len(points)
                points.append(q)
                coeff.append(0)
            k=ids[q]
            coeff[k]+=[1,-3,3,-1][j]*w
            z+=k<<(12*j)
        words.append(z+(w<<50))
    cost=sum(w>>50 for w in words)
    revenue=coeff[0]-coeff[1]+coeff[2]-coeff[3]-sum(abs(v) for v in coeff[4:])
    for i,c in enumerate(coeff):
        if c:words.append((abs(c)<<50)+((1 if c<0 else 2)<<48)+i)
    assert len(points)<4096
    assert all(w<1<<96 for w in words)
    if cost*100000>=revenue*64357:return None
    return points,words

def section(i,label,box,m,points,ws):
    a,b,c,d=box
    u,v=1-d,1-c
    txt=f'\n/- {label}, {len(ws)} rows including the point values. -/\nprivate def ws{i} : List ℕ := '+words_str(ws)+'\n'
    inputs=''
    for j,(p,q) in enumerate([(a,u),(b,u),(a,v),(b,v)]):
        txt+=f'private def v{i}_{j} : Grid := '+grid(points,m,p,q)+'\n'
        inputs+=f' v{i}_{j}'
    txt+=f'theorem block{i} : Enclosure {rat(a)} {rat(b)} {rat(u)} {rat(v)} := by\n  apply verify ws{i}{inputs}\n'
    txt+='  · decide +kernel\n'*5
    return txt
def create(src,folder):
    txts=[]; size=0; modules=[];kinds=[];cnt=0
    intro=head.replace('IntervalBalance','IntervalDirect').replace('namespace Whitney.Successive.Sums','namespace Whitney.Successive.Sums.Rounded')
    def send():
        nonlocal size
        if not txts:return
        mod=f'IntervalPlain{len(modules):03d}'
        (folder/(mod+'.lean')).write_text(intro+''.join(txts)+'end Whitney.Successive.Sums.Rounded\n')
        modules.append(mod)
        txts.clear()
        size=0
    for i,line in enumerate(gzip.open(src,'rb')):
        if i<34:continue
        label,b,m,rows=json.loads(line)
        box=tuple(map(Q,b))
        if box[1]>Q(1,32) or box[3]>Q(1,12):
            kinds.append((i,'outside',box))
            continue
        data=encode(rows,m)
        if data is None:
            kinds.append((i,'credit',box))
            continue
        if size+len(rows)>12500:send()
        txts.append(section(i,label,box,m,*data))
        kinds.append((i,'plain',box))
        cnt+=len(rows)
        size+=len(rows)
    send()
    from collections import Counter
    print(len(modules),Counter(x[1] for x in kinds),'differences',cnt)
    return kinds,modules
if __name__=='__main__':
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path('pack/Upper/sums.jsonl.gz')
    ks,ms=create(source,Path('WhitneyWork'))

