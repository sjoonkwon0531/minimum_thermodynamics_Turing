"""Pattern branches from the first linear instability, with folds located on two grids (Figs. 2b and 2c, Sec. S8).
Input: data/branch_parameters.json. Output: data/branches_first_mode.csv and data/branch_states_first_mode.npy.
About 10 to 20 minutes on two processor cores. The branch code is in turing_branches.py."""
import os, sys, json, csv, collections, multiprocessing as mp
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); data=os.path.join(here,'..','data')
import numpy as np, turing_branches as tb
Fm=lambda A:2*np.log(1+2*np.cosh(A/2))      # contrast bound for M=2
def main(out=data):
    P=json.load(open(os.path.join(data,'branch_parameters.json')))
    pars=[[('one',*p) for p in P['one']],[('two',*p) for p in P['two']]]
    with mp.get_context('spawn').Pool() as pool:
        R=dict(pool.imap_unordered(tb.run,[((g,i),p,(13.,9.)[g],96) for g in (0,1) for i,p in enumerate(pars[g])],chunksize=8))
    def lowest(o):
        """lowest resolved point of the followed segment: a fold that was found again on a grid with twice as many cells, or the onset"""
        if o['status']!='ok': return o['status'],np.nan,np.nan
        F=[q for q in o['folds'] if abs(q[2])>1e-4]; T=o['Tmin'];    # smaller end-to-end differences: the point where the path meets its own mirror image
        f=min(F,key=lambda q:q[0]) if F else None
        if f is not None and any(not np.isfinite(q[1]) or abs(q[1]/q[0]-1)>2e-3 for q in F[:F.index(f)+1]): return 'not resolved',np.nan,np.nan   # a fold passed earlier is not confirmed: the path may have left the branch
        if f is not None and f[0]<=T+1e-9 and np.isfinite(f[1]) and abs(f[1]/f[0]-1)<=2e-3: return 'fold',f[0],f[1]
        if T>=o['T_on']*(1-1e-9) and o['C']<=0: return 'onset',np.nan,np.nan
        return 'not resolved',np.nan,np.nan
    for k,o in list(R.items()):                # repeat with a finer grid, then also with shorter steps
        for n,steps,ds,d0 in ((192,1200,.3,.01),(192,1500,.05,.005),(384,1200,.2,.01)):
            if lowest(R[k])[0]=='not resolved':
                r=tb.work(pars[k[0]][k[1]],(13.,9.)[k[0]],n,steps,dsmax=ds,ds0=d0)
                if lowest(r)[0]!='not resolved': R[k]=r
    with open(os.path.join(out,'fold_candidates.csv'),'w',newline='') as fh:      # every turning point that was detected, with the reason if it was not used
        w=csv.writer(fh); w.writerow('exchanged_both,record,cells,Fc_coarse,Fc_fine,end_difference,contrast_A,mirror_asymmetry,use'.split(',')); cnt=collections.Counter()
        for (g,i),o in sorted(R.items()):
            kk=tb.Fc(pars[g][i],1.); L=lowest(o)
            for q in o.get('folds',[]):
                use='lowest point' if L[0]=='fold' and q[0]==L[1] else 'excluded: ends equal' if abs(q[2])<=1e-4 else 'higher than the lowest point' if np.isfinite(q[1]) else 'higher than the lowest point, not found on the finer grid'
                cnt[(g,use)]+=1; w.writerow([g,i,o['n']]+[f'{v:.12g}' for v in (q[0]*kk,q[1]*kk,q[2],q[5],q[6])]+[use])
        print('turning points detected:',dict(cnt))
        ex=[(q,o) for o in R.values() for q in o.get('folds',[]) if abs(q[2])<=1e-4]; print('  excluded with equal ends: %d, of these below the onset: %d, largest end difference %.1e'%(len(ex),sum(q[0]<o['T_on']*(1-1e-9) for q,o in ex),max([abs(q[2]) for q,o in ex],default=0)))
    rows=[]; states=[]
    for (g,i),o in sorted(R.items()):
        p=pars[g][i]; kk=tb.Fc(p,1.); c,f1,f2=lowest(o); red=1-f2/o['T_on_fine'] if c=='fold' else np.nan
        rows.append([g,i,o['mode'],o['n'],2*o['n'],o['T_first']*kk,o.get('T_on',np.nan)*kk,o.get('T_on_fine',np.nan)*kk,f1*kk,f2*kk,red,o.get('C',np.nan),c,o.get('end','')]+list((o['last'][0]*kk,)+o['last'][1:] if 'last' in o else (np.nan,)*4))
        if c not in ('fold','onset'): continue
        j2=o['mode']**2
        for q in o['path']:
            a,b=(p[3]/(p[1]*j2),0.) if g==0 else (p[3][0]/(p[1]*j2),p[3][1]*np.exp(-p[4]*q[0]/2)/(p[2]*j2))
            C=1/8 if b==0 else (1-1/np.cosh(min(np.sqrt(b)/2,300)))/b
            states.append((g,i,q[1],q[0]*kk,q[2],(a-b)*C<=1 or (b>0 and a<=2*b),q[4],q[3]))
    S=np.array(states,float); np.save(os.path.join(out,'branch_states_first_mode.npy'),S)
    with open(os.path.join(out,'branches_first_mode.csv'),'w',newline='') as fh:
        w=csv.writer(fh); w.writerow('exchanged_both,record,first_mode,cells_coarse,cells_fine,Fc_first_onset,Fc_onset_coarse,Fc_onset_fine,Fc_fold_coarse,Fc_fold_fine,reduction_fine,cubic_coefficient,lowest_point,end_of_segment,Fc_last,contrast_A_last,contrast_B_last,mirror_asymmetry_last'.split(','))
        w.writerows([['' if isinstance(v,float) and np.isnan(v) else f'{v:.12g}' if isinstance(v,float) else v for v in q] for q in rows])
    for g in (0,1):
        r=[q for q in rows if q[0]==g]; print('both exchanged' if g else 'one exchanged',dict(collections.Counter(q[12] for q in r)))
        print('  not resolved:',[q[1] for q in r if q[12]=='not resolved'],' oscillatory:',[q[1] for q in r if 'oscill' in q[12]])
        fo=[q for q in r if q[12]=='fold']; used=[q for q in r if q[12] in ('fold','onset')]; red=np.array([q[10] for q in fo])
        print('  first mode above 1:',sum(q[2]>1 for q in used),' subcritical by the expansion:',sum(q[11]>0 for q in r),' supercritical:',sum(q[11]<=0 for q in r))
        print('  folds more than 1%% below the onset: %d, less than 0.01%%: %d  smallest and largest reduction: %.2e %.4f'%((red>.01).sum(),(red<1e-4).sum(),red.min(),red.max()),' lowest Fc: %.4f'%min(q[9] if q[12]=='fold' else q[5] for q in used),' largest relative grid difference of a fold: %.4f'%max(abs(q[9]/q[8]-1) for q in fo))
        print('  cells of the coarse grid:',dict(collections.Counter(q[3] for q in used)),' end of the segment:',dict(collections.Counter(q[13] for q in used)))
        for e in ('near uniform state','near mirror-symmetric state'):
            l=np.array([q[14:18] for q in r if q[13]==e]); print('  %s: %d'%(e,len(l)),' contrast of a_A %.2e to %.2e, largest contrast of a_B %.2e, largest mirror asymmetry %.2e'%(l[:,1].min(),l[:,1].max(),l[:,2].max(),l[:,3].max()) if len(l) else '')
        s=S[S[:,0]==g]; gap=s[:,3]-Fm(s[:,2]); mono=s[:,4]<=1e-9; cov=s[:,5]==1
        print('  states:',len(s),' monotonic:',mono.sum(),' not monotonic:',(~mono).sum(),' of these covered by condition (b) or the short-interval result:',(~mono&cov).sum())
        print('  violations:',(gap<0).sum(),' smallest distance to the bound: monotonic %.4f, not monotonic %.4f'%(gap[mono].min(),gap[~mono].min()),' a_B at max a_A above a_B at min a_A:',(s[:,7]>0).sum())
if __name__=='__main__': main(*sys.argv[1:])
