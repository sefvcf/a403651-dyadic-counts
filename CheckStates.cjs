// Standalone reimplementation of the forward window transition in Thanh,
// Zenodo 25410610, mach.py (Machine.children) and ext222.py.
// Run with Node.js. No input files, external dependencies, or network.
'use strict';
const assert = require('node:assert/strict');
const H = 12;
const keep = new Set(), banned = new Set(), terms = [];
for (let z = 1; z <= 256; z++) {
  if (banned.has(z)) continue;
  keep.add(z);
  terms.push(z);
  const k = terms.length;
  if (k >= 3) banned.add(2 * (z + terms[k-2] - terms[k-3]));
}
const bits = f => Array.from({length:2*H+1}, (_,i) => +f(i-H)).join('');
const seed = p => bits(d => keep.has(p+d)) + ':' + p%4;
function children(key) {
  const [w, phase] = key.split(':');
  const offsets = [...w].flatMap((v,i) => v === '1' ? [i-H] : []);
  const forbidden = new Set(offsets.slice(2).map((z,i) =>
    2 * (z + offsets[i+1] - offsets[i])));
  return [0,1].map(r => bits(d => !forbidden.has(r+d)) + ':' + ((2*phase+r)%4));
}
function closure(lo,hi) {
  const states = new Set();
  for (let p = lo; p < hi; ++p) {
    states.add(seed(p));
    assert.deepEqual(children(seed(p)),[seed(2*p),seed(2*p+1)]);
  }
  // Set iteration visits newly inserted states until closure.
  for (const s of states) for (const t of children(s)) states.add(t);
  const exceptions = [...states].filter(s => +s[H] !== +(s.split(':')[1] !== '0'));
  console.log({lo,hi,states:states.size,exceptions:exceptions.length});
  return {states,exceptions};
}

const list=[...closure(50,100).states];
const D=list.map(s=>Number(s[12])-Number(s.slice(-1)!=='0'));
const trans=list.map(x=>children(x).map(y=>list.indexOf(y)));
const next=v=>trans.map(([a,b])=>v[a]+v[b]);
let v=D;
for(let j=0;j<=9;j++){const w=next(v),z=next(w);console.log(j,z.filter((x,i)=>x!==w[i]+v[i]).length);v=w}
// Independent prefix check by greedy generation, without the window recurrence.
const limit=2**20;
const taboo=new Uint8Array(limit), prefix=new Int32Array(limit+1);
let x=0,y=0;
for(let n=1;n<limit;n++){
  prefix[n+1]=prefix[n];
  if(taboo[n])continue;
  ++prefix[n+1];
  if(x>0&&2*(n+y-x)<limit)taboo[2*(n+y-x)]=1;
  x=y;y=n;
}
const F=[0,1];
for(let m=2;m<=21;m++)F[m]=F[m-1]+F[m-2];
const dev=(c,m)=>prefix[c*2**m]-3*c*2**(m-2);
let tests=0;
for(let c=1;c<=limit/128;c++){
  const a=dev(c,6),b=dev(c,7),u=13*b-21*a,v=13*a-8*b;
  if([1,3,5,12,100].includes(c))console.log({c,a,b,u,v});
  for(let m=6;c*2**m<=limit;m++){
    assert.equal(dev(c,m),u*F[m]+v*F[m+1]); ++tests;
  }
}
console.log({tests,sharp:[5,6,7].map(m=>dev(1,m))});
