// Exact exploratory first-missing-prime sieve. Run with Node.js.
// A support of k<690000 has at most two primes above 83. If it has two,
// the smaller is below 831. One block below absorbs it. The quotient by
// the block's columns leaves at most one unknown nuisance column.
'use strict';
const limit = 690000;
const cutoff = Number(process.argv[2] || 6500);
const blockSize = Number(process.argv[3] || 8);
const sieve = new Uint8Array(limit + 1);
const primes = [];
for (let n = 2; n <= limit; n++) {
  if (sieve[n]) continue;
  primes.push(n);
  for (let j = n*n; j<=limit; j+=n) sieve[j]=1;
}
const small = primes.filter(p=>p<=83);
const middle = primes.filter(p=>83<p && p<831);
const high = primes.filter(p=>p>cutoff);
const vars = primes.filter(p=>p>83);
const orders = [5,7,11,13,17];
if (83**3 >= limit || 89**3 <= limit || 831**2 <= limit || primes.find(q=>q>83)!==89 ||
    cutoff < 831 || !high.length || blockSize<1) throw Error('unsupported grouping parameters');
const tableCache = new Map();
function table(q) {
  if (tableCache.has(q)) return tableCache.get(q);
  const log = new Int32Array(q);
  for (let g=2; g<q; g++) {
    let x = 1, j=0;
    do { log[x]=j++; x=x*g%q; } while(x!==1);
    if (j===q-1) { tableCache.set(q,log); return log; }
  }
  throw Error('primitive root');
}
const mod = (x,m)=>(x%m+m)%m;
const inverse = (x,m)=>{for(let i=1;i<m;i++) if(i*x%m===1) return i; throw Error('zero pivot');};

function panel(group,ell) {
  const width=group.length, projection=[];
  const pivots=[], pivotQs=[];
  // Each pivot/remaining row is traced back to its unmodified input rows.
  const rows = primes.filter(q=>q<=cutoff && q>83 && (q-1)%ell===0 && !group.includes(q));
  for(const q of rows) {
    const L=table(q);
    const a=group.map(b=>L[b%q]%ell);
    const co=new Int32Array(width);
    for(let i=0;i<width;i++) {
      const v=a[i];
      if(!v) continue;
      const pv=pivots[i];
      if(!pv) {
        const d=inverse(v,ell), idx=pivotQs.length;
        pivotQs.push(q);
        co[idx]=1;
        for(let j=0;j<width;j++) {a[j]=a[j]*d%ell;co[j]=co[j]*d%ell;}
        pivots[i]=[a,co];
        break;
      }
      for(let j=i;j<width;j++) a[j]=mod(a[j]-v*pv[0][j],ell);
      for(let j=0;j<width;j++) co[j]=mod(co[j]-v*pv[1][j],ell);
    }
    if(a.every(x=>x===0)) projection.push([q,co]);
    // Enough coordinates to avoid accidental equality of projective columns.
    if(projection.length>=Math.ceil(44/Math.log2(ell))) break;
  }
  if(!projection.length) throw Error('no quotient coordinates for '+ell);
  const used=pivotQs.concat(projection.map(row=>row[0]));
  const logs=used.map(q=>table(q).map(a=>a%ell));
  const dimensions=projection.length;
  function key(v) {
    let first=0;
    for(const x of v) if(x) {first=x;break;}
    if(!first) return '';
    const inv=inverse(first,ell);
    let s='';
    for(const x of v) s+=String.fromCharCode(65+x*inv%ell);
    return s;
  }
  const arr=new Int32Array(pivotQs.length);
  function signature(b) {
    for(let i=0;i<arr.length;i++) arr[i]=logs[i][b%used[i]];
    const v=new Int32Array(dimensions);
    for(let i=0;i<dimensions;i++) {
      let x=logs[arr.length+i][b%used[arr.length+i]];
      for(let j=0;j<arr.length;j++) x+=projection[i][1][j]*arr[j];
      v[i]=x%ell;
    }
    return v;
  }
  // Independently check that every quotient row annihilates every nuisance base.
  for(const b of group) if(key(signature(b))!=='') throw Error('nuisance survived');
  const index=new Map(), zero=[];
  for(const p of high) {
    const s=key(signature(p));
    if(!s) zero.push(p);
    if(!index.has(s)) index.set(s,p);
    else {
      const prev=index.get(s);
      if(Array.isArray(prev)) prev.push(p); else index.set(s,[prev,p]);
    }
  }
  // If b is itself a witness modulus, that one logarithm is undefined.
  // Dropping its row permits the entire span of its column and that row's
  // projected coordinate vector, including the line of the latter alone.
  let collisions=0;
  const examples=[];
  for(const r of vars) {
    if(group.includes(r)) continue;
    const sig=signature(r), ix=used.indexOf(r);
    const keys=new Set([key(sig)]);
    if(ix>=0) {
      const err=Int32Array.from(projection,([,co],i)=>ix<arr.length ? co[ix] : Number(i===ix-arr.length));
      keys.add(key(err));
      for(let a=1;a<ell;a++) keys.add(key(sig.map((v,i)=>(v+a*err[i])%ell)));
    }
    for(const k of keys) {
      if(!k) continue;
      const matches=index.get(k);
      if(matches===undefined) continue;
      for(const p of (Array.isArray(matches)?matches:[matches])) if(p>r) {
        collisions++;
        if(examples.length<3) examples.push([p,r]);
      }
    }
  }
  return {zero:zero.length,collisions,examples,lastQ:Math.max(...used),dimensions};
}
const started=Date.now();
let worstQ=0, failures=0, totalPanels=0;
for(let start=0;start<middle.length;start+=blockSize) {
  const group=small.concat(middle.slice(start,start+blockSize));
  for(const ell of orders) {
    const data=panel(group,ell);
    failures+=data.zero+data.collisions;
    worstQ=Math.max(worstQ,data.lastQ);
    totalPanels++;
    if(data.zero+data.collisions) console.log('unresolved character',start,ell,data);
  }
}
const pairs=high.reduce((a,p)=>a+p-1,0);
console.log(JSON.stringify({cutoff,blockSize,groups:Math.ceil(middle.length/blockSize),totalPanels,
  largestWitness:worstQ,failures,highPrimes:high.length,offsetPairs:pairs,orders,forced:orders.reduce((a,b)=>a*b),
  exponentCap:Math.floor(650917/(31-Math.clz32(high[0]))),seconds:(Date.now()-started)/1000}));
if (failures || orders.reduce((a,b)=>a*b)<=Math.floor(650917/(31-Math.clz32(high[0])))) process.exitCode=1;
