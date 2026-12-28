"""Second calculation of all pattern branches (192 cells, shorter steps) and comparison with data/branches_first_mode.csv.
One row per network in data/check_of_branches.csv. A row agrees only if the second path exists, starts from the same mode and onset, and has the
same type of lowest point. Failures and missing values count as disagreements. About 55 minutes on two cores."""
import os, sys, json, csv, collections, numpy as np, multiprocessing as mp
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); import turing_branches as tb
data=os.path.join(here,'..','data'); par=json.load(open(os.path.join(data,'branch_parameters.json'))); names=('one','two')
def f(a):
    g,i=a; p=(names[g],*par[names[g]][i])
    try: o=tb.work(p,(13.,9.)[g],192,1500,dsmax=.15,ds0=.005,cmin=.98)
    except Exception as e: o=dict(status='error '+repr(e)[:80])
    return g,i,tb.Fc(p,1.),{k:v for k,v in o.items() if k!='path'},len(o.get('path',()))
def judge(r,k,o,npath):
    """returns verdict, type, fold on 192 cells, fold on 384 cells, number of unconfirmed folds passed before the lowest one"""
    if 'oscill' in r['lowest_point']: return ('agree' if o['status']==r['lowest_point'] else 'disagree'),o['status'],np.nan,np.nan,0
    if o['status']!='ok' or npath==0: return 'failed',o['status'],np.nan,np.nan,0
    if o['mode']!=int(r['first_mode']) or not abs(o['T_first']*k/float(r['Fc_first_onset'])-1)<1e-6: return 'other onset','',np.nan,np.nan,0
    F=[q for q in o['folds'] if abs(q[2])>1e-4]; q=min(F,key=lambda v:v[0]) if F else None
    near=q is not None and not o['Tmin']>=o['T_on']*(1-1e-9) and q[0]<=o['Tmin']+1e-8      # a stored state next to the fold can lie lower by a rounding error of about 1e-9
    if q is not None and (q[0]<=o['Tmin']+1e-9 or near): t,a,b='fold',q[0]*k,q[1]*k; miss=sum(not np.isfinite(v[1]) for v in F[:F.index(q)+1])
    elif o['Tmin']>=o['T_on']*(1-1e-9): t,a,b,miss='onset',np.nan,np.nan,0
    else: return 'lower state without fold','',np.nan,np.nan,0
    if t!=r['lowest_point']: return 'disagree',t,a,b,miss
    if t=='onset': return 'agree',t,a,b,0
    if miss or not np.isfinite(b): return 'fold not confirmed',t,a,b,miss
    return ('agree' if abs(b/float(r['Fc_fold_fine'])-1)<=1e-3 else 'fold differs'),t,a,b,miss
if __name__=='__main__':
    out=sys.argv[1] if len(sys.argv)>1 else data
    with mp.get_context('spawn').Pool() as P: R=P.map(f,[(g,i) for g in (0,1) for i in range(len(par[names[g]]))],chunksize=8)
    C={(r['exchanged_both'],r['record']):r for r in csv.DictReader(open(os.path.join(data,'branches_first_mode.csv')))}; rows=[]
    for g,i,k,o,m in R:
        r=C[(str(g),str(i))]; v=judge(r,k,o,m); d=abs(v[3]/float(r['Fc_fold_fine'])-1) if r['Fc_fold_fine'] else np.nan
        rows.append([g,i,v[0],v[1],m,o.get('end',''),v[2],v[3],r['Fc_fold_fine'],d,abs(v[3]/v[2]-1),v[4],(lambda F: min(F)-o['Tmin'] if F else np.nan)([q[0] for q in o.get('folds',()) if abs(q[2])>1e-4]),sum(abs(q[2])<=1e-4 for q in o.get('folds',()))])
    with open(os.path.join(out,'check_of_branches.csv'),'w',newline='') as fh:
        w=csv.writer(fh); w.writerow('exchanged_both,record,verdict,lowest_point,states,end_of_segment,Fc_fold_192,Fc_fold_384,Fc_fold_reference,difference_to_reference,difference_192_384,unconfirmed_folds,fold_minus_lowest_state_in_dmu,excluded_turning_points_with_equal_ends'.split(',')); w.writerows([['' if isinstance(x,float) and np.isnan(x) else f'{x:.12g}' if isinstance(x,float) else x for x in q] for q in rows])
    print('networks:',len(rows),' verdicts:',dict(collections.Counter((q[2],q[3]) for q in rows)))
    d=np.array([q[9] for q in rows],float); e=np.array([q[10] for q in rows],float)
    print('folds compared: %d  largest difference of the refined folds to the reference: %.2e'%(np.isfinite(d).sum(),np.nanmax(d)))
    print('refinement from 192 to 384 cells changes the fold by more than 0.2%:',[(q[0],q[1],round(q[10],5)) for q in rows if q[10]>2e-3])
    print('not in agreement:',[tuple(q[:4]) for q in rows if q[2]!='agree'])
