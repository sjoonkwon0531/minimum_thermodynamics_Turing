import Std
namespace Tensor
set_option maxRecDepth 4096
-- Inverse collocation, checked at runtime against the integer Bernstein matrices.
def inv4 : Array Int := #[36,0,0,0,0,-39,144,-108,48,-9,26,-128,240,-128,26,-9,48,-108,144,-39,0,0,0,0,36]
def den4 : Int := 9216
def inv5 : Array Int := #[240,0,0,0,0,0,-308,1200,-1200,800,-300,48,269,-1450,2950,-2300,925,-154,-154,925,-2300,2950,-1450,269,48,-300,800,-1200,1200,-308,0,0,0,0,0,240]
def den5 : Int := 750000

def choose : Nat → Nat → Nat
 | _,0 => 1
 | 0,_+1 => 0
 | n+1,i+1 => choose n i + choose n (i+1)

def invOK (n : Nat) (v : Array Int) (d : Int) : Bool := Id.run do
  if d≤0 || v.size != (n+1)^2 then return false
  for i in [:n+1] do
    for j in [:n+1] do
      let mut r : Int := 0
      for k in [:n+1] do
        r := r+v[i*(n+1)+k]!*(choose n j*k^j*(n-k)^(n-j) : Nat)
      if r != (if i==j then d else 0) then return false
  return true

structure T where
  x : Int
  y : Int
  u : Int
  a : Int
deriving Inhabited
@[inline] def add (r : T) (k : Int) (s : T) : T :=
  ⟨r.x+k*s.x,r.y+k*s.y,r.u+k*s.u,r.a+k*s.a⟩
-- 180 grid values at coordinates with denominator 1000.
def evalAt (i : Nat) : T :=
  let z : Int := 40+15*(i/36 : Nat)
  let b : Int := 820+30*(i/6%6 : Nat)
  let v : Int := 490+72*(i%6 : Nat)
  let P := 1200+z
  let D := (z+100)^2
  let A := (1000-v)*(b*(P-v)*z-D*v)
  let B := (1000-b)*b*((P-v)*z-D)
  let W := (b-v)*A*B
  ⟨P*A*B-2*A*(b*A-v*B),2*B*(b*A-v*B)-P*A*B,W,0⟩

def transform (w : Array T) (m : Array Int) (j : Nat) : Array T := Id.run do
  let stride := if j==0 then 36 else if j==1 then 6 else 1
  let size := if j==0 then 5 else 6
  let mut v := Array.mkEmpty 180
  for i in [:180] do
    let r := i/stride%size
    let p := i-r*stride
    let mut s : T := ⟨0,0,0,0⟩
    for k in [:size] do
      let h := m[r*size+k]!
      if h != 0 then s := add s h w[p+k*stride]!
    v := v.push s
  return v
def start : Array T :=
  transform (transform (transform ((Array.range 180).map evalAt) inv4 0) inv5 1) inv5 2
def midMat (n : Nat) (right : Bool) : Array Int :=
  (Array.range ((n+1)^2)).map fun k =>
    let i := k/(n+1)
    let j := k%(n+1)
    if right then Int.ofNat (choose (n-i) (n-j)*2^i)
      else Int.ofNat (choose i j*2^(n-i))
def mats := #[midMat 4 false,midMat 4 true,midMat 5 false,midMat 5 true]
def half (w : Array T) (j : Nat) (r : Bool) :=
  transform w mats[(if j==0 then 0 else 2)+(if r then 1 else 0)]! j

def test (t : T) : Bool :=
  let c := -(max t.x t.y)
  c≥0 && c+t.a≥t.u && (t.a≤0 || t.u≤0 || t.u≥2*t.a || 4*c*t.a≥t.u*t.u)
def good (th : Bool) (w : Array T) : Bool :=
  w.size == 180 && if th then w.all (fun t => t.x>0) else
     w.all (fun t => t.u≤0) || w.all test

structure Box where
  z : Nat
  b : Nat
  v : Nat
  dz : Nat
  db : Nat
  dv : Nat
def first : Box := ⟨4*2^100,82*2^100,49*2^100,6*2^100,15*2^100,36*2^100⟩
def out (b : Box) : Bool :=
   b.b+b.db < b.v+5*2^100 || (b.z+b.dz)*(100*2^100-b.v) ≤ 100*2^200

def cut (b : Box) (j : Nat) : Box × Box :=
  if j==0 then ( {b with dz:=b.dz/2}, {b with z:=b.z+b.dz/2,dz:=b.dz-b.dz/2} )
  else if j==1 then ( {b with db:=b.db/2}, {b with b:=b.b+b.db/2,db:=b.db-b.db/2} )
  else ( {b with dv:=b.dv/2}, {b with v:=b.v+b.dv/2,dv:=b.dv-b.dv/2} )

def walk (th : Bool) : Nat → Box → Array T → Nat
  | 0,_,_ => 0
  | n+1,b,w =>
    if out b || good th w then 1 else
    let j := (300-n)%3
    let p := cut b j
    let a := walk th n p.1 (half w j false)
    if a==0 then 0 else
    let c := walk th n p.2 (half w j true)
    if c==0 then 0 else a+c

def L : Int := 244071166953326723436113999414415962696604296853811
def D : Int := 10^49
def V : Int := 10^24
def init (h C : Int) (t : T) : T :=
  let delta := h*10^43-L
  let x := (D*t.x+L*t.y)*V*D
  ⟨x,x+t.y*V*D,(t.y*V*D-C*(L-D)*t.u)*delta,C*delta^2*t.u⟩
def threshold : Nat :=
  let h : Int := 24975895628249499452332585
  walk true 300 first (start.map (fun t => ⟨(h-V)*t.u-25*(V*t.x+h*t.y),0,0,0⟩))
def check (h C : Int) := walk false 300 first (start.map (init h C))
end Tensor
