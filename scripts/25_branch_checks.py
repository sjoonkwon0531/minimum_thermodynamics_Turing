"""Cross-check adaptive branch results. Optional run of the finer solver on
small folds, higher-resolution cases, step-limited paths, oscillatory cases
and Fig. 2(a). Run this from the package with a fresh script 15 directory."""
import pathlib,sys,csv,collections,importlib,multiprocessing as mp
import numpy as np
here=pathlib.Path(__file__).resolve().parent
data=here.parent/'data'
s=importlib.import_module('18_check_of_branches')
def rows(path):
    a=list(csv.DictReader(path.open()))
    r={(int(x['exchanged_both']),int(x['record'])):x for x in a}
    assert len(r)==len(a)==2903
    return r
def check(p):
    g,i,k,o,n=s.f(p)
    return p,s.judge(ref[p],k,o,n)
ref=rows(data/'branches_first_mode.csv')
if __name__=='__main__':
    b=rows(data/'check_of_branches.csv')
    assert b.keys()==ref.keys() and all(b[k]['verdict']=='agree' and b[k]['lowest_point']==v['lowest_point'] for k,v in ref.items())
    print('classification counts',collections.Counter(v['lowest_point'] for v in ref.values()))
    print('archived max relative refined fold deviation',max(float(x['difference_to_reference'] or 0) for x in b.values()))
    if len(sys.argv)>1:
        r=rows(pathlib.Path(sys.argv[1])/'branches_first_mode.csv')
        assert r.keys()==ref.keys()
        for k,x in ref.items():
            assert r[k]['lowest_point']==x['lowest_point'] and r[k]['first_mode']==x['first_mode'],k
        d=[abs(float(v['Fc_fold_fine'])-float(r[k]['Fc_fold_fine'])) for k,v in ref.items() if v['lowest_point']=='fold']
        print('matched modes and classifications',len(r),'folds',len(d),'max absolute difference',max(d))
        assert max(d)<1e-6
    S=np.load(data/'branch_states_first_mode.npy',allow_pickle=False)
    gap=S[:,3]-2*np.log(1+2*np.cosh(S[:,2]/2))
    print('archived states',len(S),'minimum slack vs half-wave curve',gap.min())
    assert gap.min()>0
    ids=[k for k,v in ref.items() if k==(0,1430) or (v['lowest_point']=='fold' and float(v['reduction_fine'])<1e-4) or v['end_of_segment']=='steps' or float(v['cells_coarse'] or 0)>96 or 'oscill' in v['lowest_point']]
    with mp.get_context('spawn').Pool(5) as pool: out=pool.map(check,ids)
    print('targeted reruns',len(out),collections.Counter((v[0],v[1]) for k,v in out))
    print('mismatches',[(k,v) for k,v in out if v[0]!='agree'])
    assert all(v[0]=='agree' for k,v in out)
