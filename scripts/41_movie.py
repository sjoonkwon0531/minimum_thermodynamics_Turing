"""Recover a spatial spectrum from the published experimental videos.
Input files are unchanged, retrieved only when --download is given. The
numerical tables can be used without downloading any video. Requires FFmpeg.
"""
from pathlib import Path
import csv,hashlib,sys,subprocess,urllib.request
import numpy as np
from scipy.fft import rfft2
from scipy.ndimage import gaussian_filter1d
sha=['67ee030c19629fe66910985078cf7bf78854fdd1be111227a20d4e9a80618ff9','926fa16d2717bdc867251596a990f63adefe64482b118e9317e9990226802ddb','fd6bfb23ea048dcaa612e802224f5cf285e27fda9ce9f1ea02c7e7bf2cb2531f']
def measure(im,bar,n):
    a=im[678-n//2:678+n//2,414-n//2:414+n//2].astype(float)
    if a.max()==a.min():return [float("nan"),float("nan"),0.]
    z=np.linspace(-1,1,n);w=np.hanning(n)
    a-=a.mean()+3*(z@a.mean(0)*z+z@a.mean(1)*z[:,None])/(n+2*n/(n-1))
    f=abs(rfft2(a*w[:,None]*w))**2
    f[:,1:-1]*=2
    rad=np.rint(np.hypot(np.fft.fftfreq(n)[:,None],np.fft.rfftfreq(n)[None,:])*n).astype(int)
    p=np.bincount(rad.ravel(),f.ravel())
    freq=np.arange(len(p))*bar/n
    k=(freq>=2)&(freq<=5)
    inside=(freq>=1)&(freq<=7)
    j=np.argmax(gaussian_filter1d(p,.65)*inside)
    return [p[k].sum()/p[inside].sum(),1/freq[j],np.sqrt(p[k].sum())/(n*np.sum(w*w))]
def run(dest,src,download):
    rows=[]
    for k,N,bar in [(4,927,178),(5,982,209),(6,598,209)]:
        path=src/f'm{k}.mp4'
        link=f'https://pmc-oa-opendata.s3.amazonaws.com/PMC9814632.1/42004_2022_800_MOESM{k}_ESM.mp4'
        if not path.exists() and download:urllib.request.urlretrieve(link,path)
        assert hashlib.sha256(path.read_bytes()).hexdigest()==sha[k-4]
        cmd=['ffmpeg','-loglevel','error','-threads','2','-i',str(path),'-an','-f','rawvideo','-pix_fmt','gray','-vsync','0','-']
        with subprocess.Popen(cmd,stdout=subprocess.PIPE) as pipe:
            for i in range(N):
                img=np.frombuffer(pipe.stdout.read(1080*828),dtype='u1').reshape(1080,828)
                if i==0:
                    assert np.sum(img[1000]<50)==bar and np.sum(img[700:982,736]<50)==bar
                if i%5:continue
                j=i/(N-1)
                stage=next((tag for l,r,tag in [(.08,.18,'early'),(.45,.63,'middle'),(.86,.96,'late')] if l<=j<=r),'other')
                for n in [448,544]:
                    rows.append([k-3,i,j,stage,n,bar,*measure(img,bar,n)])
            assert not pipe.stdout.read(1)
            assert pipe.wait()==0
    with (dest/'movie.csv').open('w',newline='') as h:
        a=csv.writer(h);a.writerow('movie frame fraction window side_px px_per_mm band_fraction peak_mm rms_band'.split());a.writerows(rows)
    summarize(rows)
def summarize(rows):
    for i in range(1,4):
        for n in [448,544]:
            for t in ['early','middle','late']:
                a=np.array([[float(x) for x in r[6:]] for r in rows if int(r[0])==i and int(r[4])==n and r[3]==t])
                a=a[np.isfinite(a[:,0])];
                if not len(a):print(i,n,t,"no variable frames");continue
                print(i,n,t,len(a),np.round(np.median(a,axis=0),4),'IQR',np.round(np.quantile(a[:,0],[.25,.75]),4))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    d=Path(sys.argv[1])
    if len(sys.argv)>2:run(d,Path(sys.argv[2]),'--download' in sys.argv)
    else:
        with (d/'movie.csv').open() as f:summarize(list(csv.reader(f))[1:])
