import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const ER=c=>({e:c}),isE=v=>v&&typeof v==='object'&&typeof v.e==='string';
const[_V,_N,_A,_R,_D,_M,_C]='#VALUE! #NUM! #N/A #REF! #DIV/0! #NAME? #CIRC!'.split(' ').map(ER),BM={TRUE:true,FALSE:false};
const fin=x=>Number.isFinite(x)?x:_N;
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const toN=v=>{
if(typeof v==='number')return v;
if(v===null)return 0;
if(isE(v))return v;
if(typeof v==='boolean')return v?1:0;
let t=v.trim(),p=t.endsWith('%');
p&&(t=t.slice(0,-1).trim());
return/^[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$/.test(t)?+t/(p?100:1):_V;
};
const toT=v=>typeof v==='string'?v:v===null?'':isE(v)?v:typeof v==='boolean'?v?'TRUE':'FALSE':''+ +v.toPrecision(15);
const toB=v=>typeof v==='boolean'?v:isE(v)?v:v===null?false:typeof v==='number'?v!==0:BM[v.toUpperCase()]??_V;
const z=(v,w)=>v??[0,'',false][rk(w)];
const ord=(a,b)=>{
a=z(a,b);
b=z(b,a);
const x=rk(a),y=rk(b);
if(x!==y)return x-y;
if(x===1)a=a.toLowerCase(),b=b.toLowerCase();
return(a>b)-(a<b);
};
const look=(v,L,t)=>{
let f=-1;
for(let k=0;k<L.length;k++){
const x=L[k];
if(x==null|isE(x)|rk(x)!==rk(v))continue;
const o=ord(x,v);
if(!t){if(!o)return k;}
else if(o*t<=0)f=k;
else break;
}
return f;
};
const bin=(op,a,b)=>{
if(op==='&')return(s=>isE(s)?s:(t=>isE(t)?t:s+t)(toT(b)))(toT(a));
if('<=>'.includes(op[0])){
if(isE(a)|isE(b))return isE(a)?a:b;
const o=ord(a,b);
return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0;
}
const x=toN(a),y=toN(b);
if(isE(x)|isE(y))return isE(x)?x:y;
if(op==='/')return y===0?_D:fin(x/y);
if(op==='^'){const p=Math.pow(x,y);return!x?y?y<0?_D:0:_N:fin(p);}
return fin(op==='+'?x+y:op==='-'?x-y:x*y);
};
const K=-2209161600000;
const RX=/\d+(?:\.\d+)?|"(?:[^"]|"")*"|\$?[A-Z]\$?\d{1,3}(?::\$?[A-Z]\$?\d{1,3})?(?![A-Za-z0-9_.(])|[A-Za-z_][A-Za-z0-9_.]*|<>|<=|>=|[-+*/^&=<>%(),]/g;
const tok=s=>s.match(RX)??[];
const rc=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const LV='<=<>>=|&|+-|*/|^'.split('|');
const parse=src=>{
const T=tok(src);
let i=0;
const S=[];
const is=v=>T[i]===v;
const eat=v=>is(v)?(i++,1):0;
const ex=l=>{
const n=l>3?un:()=>ex(l+1);
let a=n();
while(LV[l].includes(T[i]))a=['B',T[i++],a,n()];
return a;
};
const un=()=>{
let a=is('-')||is('+')?['U',T[i++],un()]:prim();
while(is('%'))a=['P',a],i++;
return a;
};
const prim=()=>{
const t=T[i++];
if(!t)throw 0;
const c=t[0];
if(c>='0'&&c<='9')return+t;
if(c==='"')return t.slice(1,-1).replaceAll('""','"');
if(t.includes(':')||/^\$?[A-Z]\$?\d{1,3}$/.test(t)){
const p=t.replaceAll('$','').split(':'),a=rc(p[0]),b=p[1]?rc(p[1]):a;
if(!p[1]){S.push(a.concat(a));return['r',a[0],a[1]];}
const q=[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];
S.push(q);
return['R',...q];
}
if(c>='A'&&c<='Z'||c>='a'&&c<='z'||c==='_'){
const w=t.toUpperCase();
if(!is('('))return w==='TRUE'?true:w==='FALSE'?false:['N',w];
i++;
const A=[];
for(;!is(')');eat(','))A.push(ex(0));
i++;
return['F',w,A];
}
const e=ex(0);
i++;
return e;
};
return{ast:ex(0),S};
};
const fmt=v=>isE(v)?v.e:typeof v==='string'?JSON.stringify(v):typeof v==='number'?v+'':v?'TRUE':'FALSE';
function run(text){
const M={};
for(const ln of text.split('\n')){
if(!ln)continue;
const[ref,s]=ln.split('\t'),[c,r]=rc(ref),f=s[0]==='=';
M[r*32+c]={p:f?parse(s.slice(1)):null,c,r,ref,v:f?undefined:s[0]==="'"?s.slice(1):BM[s]??(/^-?\d+(\.\d+)?$/.test(s)?+s:s)};
}
const F=Object.values(M).filter(x=>x.p);
const dp=x=>{
const o=new Set();
for(const s of x.p.S)for(const g of F)if(!(g.c<s[0]|g.c>s[2]|g.r<s[1]|g.r>s[3]))o.add(g);
return o;
};
const C=new Set();
for(const x of F){
const seen=new Set(dp(x));
for(const w of seen){
if(w===x){C.add(x);break;}
for(const y of dp(w))seen.add(y);
}
}
const val=(c,r)=>{
const x=M[r*32+c];
return!x?null:!x.p?x.v:C.has(x)?_C:x.v??(x.v=ev(x.p.ast)??0);
};
const rect=n=>n[0]==='R'?n:n[0]==='r'?['R',n[1],n[2],n[1],n[2]]:null;
const cellsOf=q=>{
const o=[];
for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(val(c,r));
return o;
};
const nums=A=>{
const o=[];
for(const a of A){const q=rect(a);if(q)o.push(...cellsOf(q));else o.push(toN(ev(a)));}
return o.find(isE)||o.filter(v=>typeof v==='number');
};
const wn=a=>{const v=toN(ev(a));return isE(v)?v:Math.trunc(v);};
const argc=(f,a,b)=>A=>A.length>=a&&A.length<=b?f(A):_V;
const side=(A,L)=>{
const t=toT(ev(A[0]));
if(isE(t))return t;
const n=A.length===2?wn(A[1]):1;
if(isE(n))return n;
if(n<0)return _V;
return L?t.slice(0,n):t.slice(-n||1/0);
};
const part=(A,k)=>{
let n=toN(ev(A[0]));
if(isE(n))return n;
n=Math.floor(n);
if(n<61|n>2958465)return _N;
const d=new Date(K+n*864e5);
return k?k-1?d.getUTCDate():d.getUTCMonth()+1:d.getUTCFullYear();
};
const cv=v=>typeof v==='number'||typeof v==='boolean'||typeof v==='string'&&!isE(toN(v));
const numf=f=>A=>{const x=nums(A);return isE(x)?x:f(x);};
const FN={
SUM:numf(x=>fin(x.reduce((a,b)=>a+b,0))),
AVERAGE:numf(x=>x.length?fin(x.reduce((a,b)=>a+b,0)/x.length):_D),
MIN:numf(x=>x.length?x.reduce((a,b)=>a<b?a:b):0),
MAX:numf(x=>x.length?x.reduce((a,b)=>a>b?a:b):0),
COUNT:A=>{let n=0;for(const a of A){const q=rect(a);for(const v of q?cellsOf(q):[ev(a)])n+=q?typeof v==='number':cv(v);}return n;},
IF:argc(A=>{
const c=toB(ev(A[0]));
return isE(c)?c:c?ev(A[1]):A.length===3?ev(A[2]):false;
},2,3),
VLOOKUP:argc(A=>{
const v=ev(A[0]);
if(isE(v)||v===null)return isE(v)?v:_A;
const q=rect(A[1]);
if(!q)return _V;
const col=wn(A[2]),ap=A.length===4?toB(ev(A[3])):true;
if(isE(col))return col;
if(isE(ap))return ap;
if(col<1|col>q[3]-q[1]+1)return col<1?_V:_R;
const k=look(v,cellsOf(['R',q[1],q[2],q[1],q[4]]),ap?1:0);
return k<0?_A:val(q[1]+col-1,q[2]+k);
},3,4),
INDEX:argc(A=>{
const q=rect(A[0]);
if(!q)return _V;
let row=wn(A[1]),col=1;
if(isE(row))return row;
if(A.length===3){col=wn(A[2]);if(isE(col))return col;}
else if(q[2]===q[4]&&q[3]>q[1]){col=row;row=1;}
if(row<1|col<1|row>q[4]-q[2]+1|col>q[3]-q[1]+1)return row<1|col<1?_V:_R;
return val(q[1]+col-1,q[2]+row-1);
},2,3),
MATCH:argc(A=>{
const v=ev(A[0]);
if(isE(v)||v===null)return isE(v)?v:_A;
const q=rect(A[1]);
if(!q)return _V;
let t=A.length===3?wn(A[2]):1;
if(isE(t))return t;
t=Math.sign(t);
if(q[2]-q[4]&&q[1]-q[3])return _A;
const k=look(v,cellsOf(q),t);
return k<0?_A:k+1;
},2,3),
CONCAT:A=>{
let s='';
for(const a of A){
const q=rect(a);
for(const v of q?cellsOf(q):[ev(a)]){const t=toT(v);if(isE(t))return t;s+=t;}
}
return s;
},
LEFT:argc(A=>side(A,1),1,2),
RIGHT:argc(A=>side(A,0),1,2),
LEN:argc(A=>{
const t=toT(ev(A[0]));
return isE(t)?t:t.length;
},1,1),
DATE:argc(A=>{
const p=A.map(wn),e=p.find(isE);
if(e)return e;
if(p[0]<1900|p[0]>9999)return _N;
const s=(Date.UTC(p[0],p[1]-1,p[2])-K)/864e5;
return s>=61&s<=2958465?s:_N;
},3,3),
YEAR:argc(A=>part(A,0),1,1),
MONTH:argc(A=>part(A,1),1,1),
DAY:argc(A=>part(A,2),1,1),
};
const EV={
r:n=>val(n[1],n[2]),
R:()=>_V,
N:()=>_M,
U:n=>{const v=ev(n[2]),x=toN(v);return n[1]==='+'?v:isE(x)?x:-x||0;},
P:n=>{const x=toN(ev(n[1]));return isE(x)?x:x/100;},
F:n=>FN[n[1]]?FN[n[1]](n[2]):_M,
B:n=>bin(n[1],ev(n[2]),ev(n[3])),
};
const ev=n=>typeof n!=='object'?n:EV[n[0]](n);
return F.map(x=>`${x.ref}\t${fmt(val(x.c,x.r))}\n`).join('');
}
for(const id of readdirSync(I))mkdirSync(`${O}/${id}`,{recursive:true}),writeFileSync(`${O}/${id}/values.txt`,run(readFileSync(`${I}/${id}/workbook.txt`,'utf8')));
