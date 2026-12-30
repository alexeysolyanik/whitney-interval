from genface import *
def write():
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path('pack/Upper/sums.jsonl.gz')
    data=gzip.open(src,'rb')
    items=[]
    generated=[]
    targets={}
    for i,line in enumerate(data):
        if i<34:continue
        label,box=json.loads(line.split(b'],',1)[0]+b']]')
        a,b,c,d=map(Q,box)
        if b<=Q(1,32) and d<=Q(1,12):continue
        record=json.loads(line)
        txt=section(i,record)
        targets[i]=txt
        items.append((i,len(record[3])))
    print('Totals',len(items),sum(k for i,k in items))
    chunks=[[]];size=0
    for i,k in items:
        if size+k>6000:chunks.append([]);size=0
        chunks[-1].append(i)
        size+=k
    for j,c in enumerate(chunks):
        n='IntervalOuter%02d'%j
        generated.append(n)
        text=head.replace('IntervalBalance','IntervalVertices')+''.join(targets[i] for i in c)
        text+='end Whitney.Successive.Sums\n'
        Path('WhitneyWork/'+n+'.lean').write_text(text)
    text='import WhitneyLean\nimport WhitneyWork.IntervalRestrict\n'+''.join('import WhitneyWork.'+n+'\n' for n in generated)
    text+='namespace Whitney.Successive.Sums\nopen Whitney.Maximum\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
    rest=[]
    i=34
    while i<6454:
        if i in targets:
            text+=f'theorem outer{i} : Batch {i} {i+1} := single {i} (seal_box (test := block{i}) (by decide +kernel))\n'
            j=i+1
        else:
            j=i+1
            while j<6454 and j not in targets and j-i<128:j+=1
            text+=f'theorem outer{i} : Batch {i} {j} := tight_range {i} {j-i} (by decide +kernel)\n'
        rest.append('outer'+str(i))
        i=j
    def rec(t):
        if len(t)==1:return t[0]
        j=len(t)//2
        return '(Lower.Data.Span.join '+rec(t[:j])+' '+rec(t[j:])+')'
    text+='\ntheorem located : Batch 34 6454 :=\n  '+rec(rest)+'\nend Whitney.Successive.Sums\n'
    Path('WhitneyWork/IntervalOuter.lean').write_text(text)
    print(generated)
if __name__=='__main__':write()

