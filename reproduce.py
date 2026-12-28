"""Use a fresh output directory. All archived data remain unchanged."""
import sys,os,subprocess,argparse,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
def main():
    if not __debug__:raise RuntimeError('Run with assertions')
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path)
    p.add_argument('--full',action='store_true',help='repeat branch continuation, initial directions, network screens, and optimization')
    p.add_argument('--refine-all',action='store_true',help='also run the expensive refinement for all branches')
    a=p.parse_args();dest=a.output.resolve();dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()):raise SystemExit("Choose an empty output directory")
    checks=(root/'SHA256SUMS.txt').read_text().splitlines()
    for line in checks:
        h,n=line.split('  ',1)
        if hashlib.sha256((root/n).read_bytes()).hexdigest()!=h:raise ValueError(n)
    print('Verified',len(checks),'archived file hashes.',flush=True)
    def run(i,*args):
        src,=(root/'scripts').glob(str(i)+'_*.py')
        print(src.name,flush=True)
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MPLBACKEND='Agg',PYTHONDONTWRITEBYTECODE='1')
        with (dest/(src.stem+'.txt')).open('w') as log:
            subprocess.run([sys.executable,str(src),*map(str,args)],env=env,cwd=dest,stdout=log,stderr=subprocess.STDOUT,check=True)
    run(14);run(23,dest);run(24,dest);run(26,dest);run(27);run(28,dest);run(29,dest);run(30,dest);run(31,dest);run(32,dest);run(33,dest)
    run(34,dest);run(35);run(36,dest);run(38,dest);run(37,dest);run(39,dest)
    run(41,root/"data");run(42,dest);run(43,dest);run(44,dest);run(45);run(46);run(47);run(48);run(49)
    run(51,dest);run(52,dest);run(53,dest);run(54);run(55);run(56)
    assert (dest/"spectrum.csv").read_text()==(root/"data/spectrum.csv").read_text()
    for n in ['fixed_chi.csv','witness_checks.csv','cap_sequence.csv','weighted_sequence.csv','transport.csv','corners.csv','triangles.csv','capped.csv','frontier.csv','brackets.csv','caplimit.csv','thresholds.csv','excess.csv','general.csv','hidden.csv','octic.csv','gate_synthetic.csv','gate_example.csv']:
        if (dest/n).read_text()!=(root/'data'/n).read_text():print('Review rounding differences in',n)
    print("Independent return bounds, exact centered sign checks and rational controls",flush=True)
    with (dest/'independent.txt').open('w') as log:
        subprocess.run(['sh',str(root/'independent'/'run.sh')],stdout=log,check=True)
    if (dest/'independent.txt').read_bytes()!=(root/'verification/R13/independent.txt').read_bytes():
        raise ArithmeticError("independent replay differs")
    if a.full:
        run(50)
        run(15,dest);run(19);run(21);run(22,dest)
        run(25,dest)
    else:
        run(25)
    if a.refine_all:run(18,dest)
    print('Completed. Inspect numerical logs in',dest)
if __name__=='__main__':main()
