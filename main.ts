import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let WORK=0;const CAP=11e6;
function prepLine(cells,clue){const k=clue.length,off=[0];for(let j=0;j<k;j++)off.push(off[j]+clue[j]+1);const S=off[k]+1;
let fillMask=0n,r0Mask=0n,endMask=0n,acceptMask=0n;
const fillArr=new Uint8Array(S),r0Arr=new Uint8Array(S),endArr=new Uint8Array(S),accArr=new Uint8Array(S);
for(let j=0;j<=k;j++){r0Arr[off[j]]=1;if(j<k){endArr[off[j]+clue[j]]=1;for(let r=0;r<clue[j];r++)fillArr[off[j]+r]=1}}
accArr[off[k]]=1;if(k>0)accArr[off[k-1]+clue[k-1]]=1;
for(let t=0;t<S;t++){const b=1n<<BigInt(t);if(fillArr[t])fillMask|=b;if(r0Arr[t])r0Mask|=b;if(endArr[t])endMask|=b;if(accArr[t])acceptMask|=b}
return{cells,S,fillMask,r0Mask,endMask,acceptMask,fillArr,r0Arr,endArr,accArr,marg:new Float64Array(cells.length).fill(.5)}}
function parse(t){const L=t.trim().split('\n'),[W,H]=L[0].split(' ').map(Number);
const cl=s=>{const a=s.trim().split(/\s+/).map(Number);return a.length===1&&a[0]===0?[]:a};
const rc=L.slice(1,1+H).map(cl),cc=L.slice(1+H,1+H+W).map(cl),lines=[];
for(let y=0;y<H;y++){const c=new Int32Array(W);for(let x=0;x<W;x++)c[x]=y*W+x;lines.push(prepLine(c,rc[y]))}
for(let x=0;x<W;x++){const c=new Int32Array(H);for(let y=0;y<H;y++)c[y]=y*W+x;lines.push(prepLine(c,cc[x]))}
return{W,H,lines}}
const FSCR=new Array(72),CF=new Float64Array(72*74),CB=new Float64Array(72*74),WF=new Float64Array(72),WE=new Float64Array(72),FLO=new Int32Array(72),FHI=new Int32Array(72),CHSCR=new Int32Array(160),MSCR=new Float64Array(72);
function lineSolve(L,g){WORK+=5;const{cells,fillMask,r0Mask,endMask,acceptMask}=L,n=cells.length,F=FSCR;
let f=1n;F[0]=f;let unk=0;
for(let i=0;i<n;i++){const v=g[cells[i]];let nf=0n;if(v===0)unk++;if(v!==2)nf|=(f&fillMask)<<1n;if(v!==1)nf|=(f&r0Mask)|((f&endMask)<<1n);f=nf;F[i+1]=f;if(f===0n)return-1}
if((f&acceptMask)===0n)return-1;
if(unk===0)return 0;
let b=acceptMask,chn=0;
for(let i=n-1;i>=0;i--){const v=g[cells[i]];
if(v===0){const bs=b>>1n,canF=(F[i]&fillMask&bs)!==0n,canE=((F[i]&r0Mask&b)|(F[i]&endMask&bs))!==0n;
if(!canF&&!canE)return-1;
if(canF&&!canE){CHSCR[chn++]=cells[i];CHSCR[chn++]=1}else if(canE&&!canF){CHSCR[chn++]=cells[i];CHSCR[chn++]=2}}
const bs=b>>1n;let nb=0n;if(v!==2)nb|=bs&fillMask;if(v!==1)nb|=(b&r0Mask)|(bs&endMask);b=nb}
return chn}
function lineBP(P,S,li,damp,gamma){WORK+=20;const L=P.lines[li],{cells,S:NS,fillArr,r0Arr,endArr,accArr}=L,n=cells.length,isRow=li<P.H,wF=WF,wE=WE;
for(let i=0;i<n;i++){const v=S.g[cells[i]];if(v===1){wF[i]=1;wE[i]=0}else if(v===2){wF[i]=0;wE[i]=1}else{const p=isRow?P.lines[P.H+i].marg[li]:P.lines[i].marg[li-P.H];wF[i]=p;wE[i]=1-p}}
const cf=CF,cb=CB;cf.fill(0,0,(n+1)*NS);cf[0]=1;cb.fill(0,0,(n+1)*NS);
const flo=FLO,fhi=FHI;flo[0]=0;fhi[0]=0;
for(let i=0;i<n;i++){const a=i*NS,b=(i+1)*NS,wf=wF[i],we=wE[i];let lo=NS,hi=-1;const t0=flo[i],t1=Math.min(NS-1,fhi[i]+1);
for(let t=t0;t<=t1;t++){let val=0;if(t>0&&fillArr[t-1])val+=wf*cf[a+t-1];if(r0Arr[t])val+=we*cf[a+t];if(t>0&&endArr[t-1])val+=we*cf[a+t-1];cf[b+t]=val;if(val>0){if(t<lo)lo=t;hi=t}}
flo[i+1]=lo;fhi[i+1]=hi}
let total=0;for(let t=0;t<NS;t++){cb[n*NS+t]=accArr[t];total+=accArr[t]*cf[n*NS+t]}
if(total<=0)return 0;
let maxD=0;
for(let i=n-1;i>=0;i--){const a=i*NS,b=(i+1)*NS,wf=wF[i],we=wE[i];let mf=0,me=0;const needM=S.g[cells[i]]===0;
for(let s=flo[i];s<=fhi[i];s++){let val=0;const fd=fillArr[s]?s+1:-1,rd=r0Arr[s]?s:-1,ed=endArr[s]?s+1:-1;
if(fd>=0)val+=wf*cb[b+fd];if(rd>=0)val+=we*cb[b+rd];if(ed>=0)val+=we*cb[b+ed];cb[a+s]=val;
if(needM){const cfs=cf[a+s];if(cfs!==0){if(fd>=0)mf+=cfs*cb[b+fd];if(rd>=0)me+=cfs*cb[b+rd];if(ed>=0)me+=cfs*cb[b+ed]}}}
if(needM){const tot=mf+me,nm=tot>0?mf/tot:.5,om=L.marg[i];let dm=om+(nm-om)*(1-damp);
if(gamma>0){const dc=Math.min(1-1e-9,Math.max(1e-9,dm)),o=Math.pow(dc/(1-dc),1+gamma);dm=o/(1+o)}
L.marg[i]=dm;const d=Math.abs(dm-om);if(d>maxD)maxD=d}}
return maxD}
function belief(P,ci){WORK+=.02;const y=(ci/P.W)|0,x=ci%P.W,pr=P.lines[y].marg[x],pc=P.lines[P.H+x].marg[y],a=Math.min(1-1e-9,Math.max(1e-9,pr)),b=Math.min(1-1e-9,Math.max(1e-9,pc)),o=(a/(1-a))*(b/(1-b));return o/(1+o)}
function setCell(P,S,ci,v){S.g[ci]=v;S.u--;const y=(ci/P.W)|0,x=ci%P.W;S.lu[y]--;S.lu[P.H+x]--;S.pend[y]=1;S.pend[P.H+x]=1}
function pr(P,ci){return[(ci/P.W)|0,P.H+ci%P.W]}
function propagate(P,S,queue){const inq=new Uint8Array(P.lines.length);for(const li of queue)inq[li]=1;
while(queue.length){const li=queue.pop();inq[li]=0;const L=P.lines[li];
if(L.snap){let same=true;for(let i=0;i<L.cells.length;i++)if(S.g[L.cells[i]]!==L.snap[i]){same=false;break}if(same)continue}
const chn=lineSolve(L,S.g);if(chn<0)return false;
if(chn===0){if(!L.snap)L.snap=new Int8Array(L.cells.length);for(let i=0;i<L.cells.length;i++)L.snap[i]=S.g[L.cells[i]]}
for(let i=0;i<chn;i+=2){const ci=CHSCR[i];setCell(P,S,ci,CHSCR[i+1]);const pl=li<P.H?P.H+(ci%P.W):(ci/P.W)|0;if(!inq[pl]){inq[pl]=1;queue.push(pl)}}}
return true}
function trySet(P,S,ci,v){setCell(P,S,ci,v);return propagate(P,S,pr(P,ci))}
function copyS(S){WORK+=2;return{g:S.g.slice(),u:S.u,lu:S.lu.slice(),pend:S.pend.slice()}}
function cands(P,S,kf){const c=[];for(let ci=0;ci<S.g.length;ci++)if(S.g[ci]===0)c.push([kf(ci),ci]);c.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);return c}
function probeLoop(P,S,cap,kf,lim){let progress=true;
while(progress&&S.u>0&&WORK<cap){progress=false;
for(const[,ci]of cands(P,S,kf).slice(0,lim)){if(WORK>=cap||S.u===0)break;if(S.g[ci]!==0)continue;
let forced=0;
for(const v of[1,2]){const S2=copyS(S);if(!trySet(P,S2,ci,v)){forced=3-v;break}}
if(forced){if(!trySet(P,S,ci,forced))return false;progress=true}}}
return true}
function probeFull(P,S,cap){return probeLoop(P,S,cap,ci=>-Math.abs(belief(P,ci)-.5),1e9)}
function lineCountsPlain(L,g){WORK+=20;const{cells,S:NS,fillArr,r0Arr,endArr,accArr}=L,n=cells.length,cf=CF;
cf.fill(0,0,(n+1)*NS);cf[0]=1;
for(let i=0;i<n;i++){const v=g[cells[i]],a=i*NS,b=(i+1)*NS;
for(let t=0;t<NS;t++){let val=0;
if(v!==2&&t>0&&fillArr[t-1])val+=cf[a+t-1];
if(v!==1){if(r0Arr[t])val+=cf[a+t];if(t>0&&endArr[t-1])val+=cf[a+t-1]}
cf[b+t]=val}}
let total=0;for(let t=0;t<NS;t++)total+=accArr[t]*cf[n*NS+t];
return total}
function placements(L,g,limit){WORK+=60;const{cells,fillMask,r0Mask,endMask,acceptMask,fillArr,r0Arr,endArr}=L,n=cells.length,B=new Array(n+1);
let b=acceptMask;B[n]=b;
for(let i=n-1;i>=0;i--){const v=g[cells[i]],bs=b>>1n;let nb=0n;if(v!==2)nb|=bs&fillMask;if(v!==1)nb|=(b&r0Mask)|(bs&endMask);b=nb;B[i]=b}
const res=[],cur=new Int8Array(n),bit=(i,s)=>(B[i]>>BigInt(s))&1n;
const rec=(i,s)=>{if(res.length>=limit)return;if(i===n){res.push(cur.slice());return}const v=g[cells[i]];
if(v!==2&&fillArr[s]&&bit(i+1,s+1)){cur[i]=1;rec(i+1,s+1)}
if(v!==1){if(r0Arr[s]&&bit(i+1,s)){cur[i]=2;rec(i+1,s)}if(endArr[s]&&bit(i+1,s+1)){cur[i]=2;rec(i+1,s+1)}}};
rec(0,0);WORK+=res.length*3;return res}
function bpResidual(P,S,capCalls,eps,damp,gamma){let calls=0;
while(calls<capCalls){let bl=-1,bd=eps;
for(let li=0;li<P.lines.length;li++)if(S.lu[li]>0&&S.pend[li]>bd){bd=S.pend[li];bl=li}
if(bl<0)break;
S.pend[bl]=0;calls++;const L=P.lines[bl];MSCR.set(L.marg);lineBP(P,S,bl,damp,gamma);
const isRow=bl<P.H;
for(let i=0;i<L.cells.length;i++){const d=Math.abs(L.marg[i]-MSCR[i]);if(d>0){const pl=isRow?P.H+i:i;if(d>S.pend[pl])S.pend[pl]=d}}}}
function endgame(P,S,cap){WORK+=150;
if(!probeLoop(P,S,cap,ci=>Math.min(S.lu[(ci/P.W)|0],S.lu[P.H+ci%P.W]),300))return null;
if(S.u===0)return S;
if(WORK>=cap)return null;
let bl=-1,bpl=1e18;
for(let li=0;li<P.lines.length;li++){if(S.lu[li]===0)continue;const pl=lineCountsPlain(P.lines[li],S.g);if(pl>1&&pl<bpl){bpl=pl;bl=li}}
if(bl>=0&&bpl<=512){const L=P.lines[bl],pls=placements(L,S.g,513);
const scored=pls.map(pl=>{let sc=0;for(let i=0;i<L.cells.length;i++){const ci=L.cells[i];if(S.g[ci]===0){const p=belief(P,ci);sc+=pl[i]===1?Math.log(p+1e-9):Math.log(1-p+1e-9)}}return[-sc,pl]});
scored.sort((a,b)=>a[0]-b[0]);
for(const[,pl]of scored){const S2=copyS(S),q=[bl];
for(let i=0;i<L.cells.length;i++){const ci=L.cells[i];if(S2.g[ci]===0){setCell(P,S2,ci,pl[i]);q.push(bl<P.H?P.H+(ci%P.W):(ci/P.W)|0)}}
if(propagate(P,S2,q)){const r=endgame(P,S2,cap);if(r)return r}
if(WORK>=cap)return null}
return null}
const cand=cands(P,S,ci=>-Math.abs(belief(P,ci)-.5));
let best=-1,bestScore=-1,bestOrder=[1,2];
for(const[,ci]of cand.slice(0,10)){const gains=[0,0];
for(const v of[1,2]){const S2=copyS(S);gains[v-1]=trySet(P,S2,ci,v)?S.u-S2.u:-1}
if(gains[0]<0&&gains[1]<0)return null;
if(gains[0]<0||gains[1]<0){if(!trySet(P,S,ci,gains[0]<0?2:1))return null;return endgame(P,S,cap)}
const sc=Math.min(gains[0],gains[1])*1000+Math.max(gains[0],gains[1]);
if(sc>bestScore){bestScore=sc;best=ci;bestOrder=gains[0]>=gains[1]?[1,2]:[2,1]}
if(WORK>=cap)return null}
if(best<0)return null;
for(const v of bestOrder){const S2=copyS(S);if(trySet(P,S2,best,v)){const r=endgame(P,S2,cap);if(r)return r}if(WORK>=cap)return null}
return null}
function hash01(a,b){return((a*2654435761+b*40503)>>>0)/4294967296}
function freshS(P){const lu=new Int32Array(P.lines.length);for(let y=0;y<P.H;y++)lu[y]=P.W;for(let x=0;x<P.W;x++)lu[P.H+x]=P.H;return{g:new Int8Array(P.W*P.H),u:P.W*P.H,lu,pend:new Float64Array(P.lines.length).fill(1)}}
function allL(P){return P.lines.map((_,i)=>i)}
function bpSolve(P,cap,damp,gamma,pert,initAmp,useProbe){
for(let attempt=0;;attempt++){const acap=attempt===0&&WORK+((cap-WORK)*.5|0)<cap?Math.min(cap,WORK+((cap-WORK)*.9|0)):cap;
const pertA=pert+attempt*101,initA=Math.min(.9,initAmp+attempt*.25);
let S=freshS(P);propagate(P,S,allL(P));if(S.u===0)return S;
for(let li=0;li<P.lines.length;li++){const L=P.lines[li];for(let i=0;i<L.marg.length;i++)L.marg[i]=.5+initA*(hash01(li*131+i,pertA)-.5)}
bpResidual(P,S,6000,1e-3,damp,gamma);
if(useProbe){if(!probeFull(P,S,Math.min(acap,WORK+((acap-WORK)*.4|0))))return null;if(S.u===0)return S;bpResidual(P,S,1000,2e-3,damp,gamma)}
const frames=[];let backjumps=0,probed=false,tightDone=false,minU=1e9,prevStrong=new Map(),emptyStreak=0;
const pushF=(ci,v,conf)=>frames.push({S:copyS(S),ci,v,conf,flip:false});
const backjump=()=>{backjumps++;
while(true){let bi=-1,bc=1e9;
for(let i=0;i<frames.length;i++)if(!frames[i].flip&&frames[i].conf<=bc){bc=frames[i].conf;bi=i}
if(bi<0)return false;
const fr=frames[bi];fr.flip=true;frames.length=bi+1;S=copyS(fr.S);
if(trySet(P,S,fr.ci,3-fr.v)){bpResidual(P,S,1000,2e-3,damp,gamma);prevStrong=new Map();emptyStreak=0;return true}
if(WORK>=acap)return false}};
const tryEnd=()=>{const r=endgame(P,copyS(S),acap);if(r)return r;if(WORK>=acap)return 1;return backjump()?0:1};
let restart=false;
while(S.u>0){if(WORK>=acap){restart=WORK<cap;break}
if(S.u<minU)minU=S.u;
if(backjumps>40||(backjumps>12&&minU>900)){restart=WORK<cap;break}
const strong=[];
for(let ci=0;ci<S.g.length;ci++){if(S.g[ci]!==0)continue;const p=belief(P,ci),conf=Math.abs(p-.5);if(conf>.497)strong.push([ci,p>=.5?1:2,conf])}
if(S.u<=1300){const te=tryEnd();if(te===1){restart=WORK<cap;break}if(te)return te;continue}
if(!strong.length){
if(S.u>600){
if(!tightDone){tightDone=true;bpResidual(P,S,8000,1e-4,damp,gamma);continue}
if(!probed){probed=true;if(!probeFull(P,S,Math.min(acap,WORK+((acap-WORK)*.3|0)))){restart=WORK<cap;break}if(S.u===0)return S;bpResidual(P,S,2000,1e-3,damp,gamma);continue}
let best=-1,bs=-1,bp=.5;
for(let ci=0;ci<S.g.length;ci++){if(S.g[ci]!==0)continue;const p=belief(P,ci);let sc=Math.abs(p-.5);if(pertA)sc+=.02*hash01(ci,pertA);if(sc>bs){bs=sc;best=ci;bp=p}}
if(best<0)return S;
const conf=Math.abs(bp-.5),v=bp>=.5?1:2;
pushF(best,v,conf);
if(!trySet(P,S,best,v)){if(!backjump()){restart=WORK<cap;break}continue}
bpResidual(P,S,600,2e-3,damp,gamma);continue}
const te=tryEnd();if(te===1){restart=WORK<cap;break}if(te)return te;continue}
strong.sort((a,b)=>b[2]-a[2]||a[0]-b[0]);
let commitSet=strong.filter(([ci,v,conf])=>conf>.4995||prevStrong.get(ci)===v);
prevStrong=new Map(strong.map(([ci,v])=>[ci,v]));
if(!commitSet.length){emptyStreak++;if(emptyStreak>=2){commitSet=strong;emptyStreak=0}else{bpResidual(P,S,700,4e-3,damp,gamma);continue}}else emptyStreak=0;
let okAll=true;
for(const[ci,v,conf]of commitSet){if(S.g[ci]!==0)continue;pushF(ci,v,conf);if(!trySet(P,S,ci,v)){okAll=false;break}}
if(!okAll){if(!backjump()){restart=WORK<cap;break}continue}
bpResidual(P,S,700,4e-3,damp,gamma)}
if(S.u===0)return S;
if(!restart)return null}}
function verify(P,S){for(let li=0;li<P.lines.length;li++)if(lineSolve(P.lines[li],S.g)<0)return false;return true}
function ok(P,S){return S.u===0&&verify(P,S)}
function solveOne(P,cap,seedOff){const S0=freshS(P);propagate(P,S0,allL(P));if(S0.u===0)return S0;
const best={g:S0.g.slice(),u:S0.u};
const passes=[[.25,.05,13,.5,0,.35],[.2,0,131,.9,0,.25],[.4,0,29,.8,1,.2],[.15,.05,257,.85,1,.2],[.35,0,0,0,0,.2],[.22,0,389,1,0,.2],[.3,.02,41,.65,1,.2],[.12,.08,521,.7,1,.2],[.18,.03,197,.75,1,.2],[.5,0,7,.3,1,1]];
for(let pi=0;pi<passes.length;pi++){const[damp,gamma,pert,initAmp,useProbe,frac]=passes[pi];
const minSlice=pi===1?8e5:4e5,pc=frac>=1?cap:Math.min(cap,WORK+Math.max(minSlice,((cap-WORK)*frac|0)));
const r=bpSolve(P,pc,damp,gamma,pert+seedOff,initAmp,useProbe);
if(r&&verify(P,r))return r;
if(WORK>=cap)break}
return best}
const ids=readdirSync(I).sort(),puzzles=ids.map(id=>({id,P:parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'))}));
puzzles.sort((a,b)=>a.P.W*a.P.H-b.P.W*b.P.H);
const solved=new Map();
for(let pi=0;pi<puzzles.length;pi++){const{id,P}=puzzles[pi],remaining=puzzles.length-pi,cap=WORK+Math.max(25e4,((CAP-WORK)/remaining)|0),S=solveOne(P,Math.min(CAP,cap),0);solved.set(id,ok(P,S)?S:null)}
for(let round=1;round<=3;round++){const failed=puzzles.filter(({id})=>!solved.get(id));if(!failed.length||WORK>=CAP)break;
let rem=failed.length;
for(const{id,P}of failed){if(WORK>=CAP)break;const cap=WORK+Math.max(25e4,((CAP-WORK)/rem)|0);rem--;const S=solveOne(P,Math.min(CAP,cap),round*1000);if(ok(P,S))solved.set(id,S)}}
for(const{id,P}of puzzles){let S=solved.get(id);if(!S){S=freshS(P);propagate(P,S,allL(P))}
let out='';for(let y=0;y<P.H;y++){for(let x=0;x<P.W;x++)out+=S.g[y*P.W+x]===1?'#':'.';out+='\n'}
mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),out)}
