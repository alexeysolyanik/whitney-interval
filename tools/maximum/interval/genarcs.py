from genface import *
def layers(q,rec):
    a,b,m,z,terms=rec
    pts=[(0,0,0),(m,0,0),(0,-m,m),(0,0,m)]+[(0,0,j*m//6) for j in [2,3,4,5]]
    assert m%6==0
    coeff=[40*z,0,0,0,-120*z,19*z,0,0]
    ids={p:i for i,p in enumerate(pts)}
    words=[]
    for i,j,k,l,w in terms:
        args=[(i+t*k,0,j+t*l) for t in range(4)]
        w*=20 if z else 1
        if w<0:w=-w;args.reverse()
        word=w<<50
        for d,pt in enumerate(args):
            if pt not in ids:
                ids[pt]=len(pts)
                pts.append(pt);coeff.append(0)
            h=ids[pt]
            coeff[h]+=w*[1,-3,3,-1][d]
            word+=h<<(12*d)
        words.append(word)
    cost=sum(w>>50 for w in words)+20*z
    revenue=coeff[0]-coeff[1]+coeff[2]-coeff[3]-sum(abs(v) for v in coeff[4:])
    assert cost*10**9<revenue*644999823,(q,float(cost/revenue))
    for j,c in enumerate(coeff):
        if c:words.append((abs(c)<<50)+((1 if c<0 else 2)<<48)+j)
    assert len(pts)<4096 and max(words)<1<<96
    txt=f'\n/- Length interval {a} to {b}, {len(terms)} differences. -/\n'
    txt+=f'private def w{q} : List ℕ := '+words_str(words)+'\n'
    for label,v in [('left',a),('right',b)]:
        txt+=f'private def {label}{q} : Grid := '+grid(pts,m,v,0)+'\n'
    txt+=f'theorem Arc{q} : Arc {rat(a)} {rat(b)} := by\n'
    txt+=f'  apply arc_check w{q} {z} left{q} right{q}\n'
    return txt+'  · decide +kernel\n'*3
def merge(a,b):
    if b==a+1:return 'Arc'+str(a)
    k=(a+b)//2
    return '(Arc.merge '+merge(a,k)+' '+merge(k,b)+' (by decide +kernel))'
def main():
    data=json.loads(Path(sys.argv[1]).read_text())
    l,m,x=data['edge']
    rows=[(0,Q(1,l),m,0,[(i,0,k,0,w) for i,k,w in x])]
    for a,b,m,z,x in data['general']:
        rows.append((1/Q(b),1/Q(a),m,z,x))
    rows.sort()
    assert len(rows)==93
    for i in range(0,len(rows),12):
        text=head.replace('IntervalBalance','IntervalOrientation')
        for q in range(i,min(i+12,len(rows))):text+=layers(q,rows[q])
        text+='end Whitney.Successive.Sums\n'
        Path(f'WhitneyWork/IntervalArcs{i//12}.lean').write_text(text)
    text='import WhitneyLean\n'+''.join(f'import WhitneyWork.IntervalArcs{i}\n' for i in range(8))
    text+='namespace Whitney.Successive.Sums\ntheorem allArcs : Arc 0 Atlas.third :=\n  '+merge(0,len(rows))+'\nend Whitney.Successive.Sums\n'
    Path('WhitneyWork/IntervalArcs.lean').write_text(text)
if __name__=='__main__':main()

