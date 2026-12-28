"""Parse candidates.txt into predicate functions on a feature dict."""
def load():
    R=[]
    for l in open('candidates.txt'):
        if l.startswith('#') or not l.strip():continue
        name,expr=l.rsplit(':',1);rid=name.split()[0];R.append((rid,name.strip(),expr.strip()))
    return R
def ev(expr,f):return bool(eval(expr,{},dict(f)))
def score(pred,gold):
    tp=sum(p and g for p,g in zip(pred,gold));fp=sum(p and not g for p,g in zip(pred,gold))
    fn=sum((not p) and g for p,g in zip(pred,gold));tn=sum((not p) and (not g) for p,g in zip(pred,gold))
    P=tp+fn;N=fp+tn;bal=((tp/P if P else 0)+(tn/N if N else 0))/2
    return dict(tp=tp,fp=fp,fn=fn,tn=tn,bal=bal,acc=(tp+tn)/max(1,P+N))
