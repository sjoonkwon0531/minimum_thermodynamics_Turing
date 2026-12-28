import Std

/- A fresh implementation of the entire outer interval search. All operations
   are on unbounded natural numbers. No C++ code or serialized tree is read. -/
namespace Large
def B : Nat := 100000000
def E (ext : Bool) : Nat := if ext then 2520040000 else 2510010000
def tau (ext : Bool) : Nat := if ext then (402*B+601)/602 else (401*B+600)/601
@[inline] def lo (x y : Nat) (d : Nat := B) := x*y/d
@[inline] def hi (x y : Nat) (d : Nat := B) := (x*y+d-1)/d
def newton (x : Nat) : Nat → Nat → Nat
  | 0,r => r
  | n+1,r =>
    let y := (r+x/r)/2
    if y < r then newton x n y else r
def root (x : Nat) := if x == 0 then 0 else newton x 12 (2^((x.log2+2)/2))
def okRoot (x r : Nat) : Bool := r*r ≤ x && x < (r+1)*(r+1)
def current (ext : Bool) (f w d : Nat) : Nat :=
  let E := E ext
  let tau := tau ext
  if f == 0 || E ≤ d then 0 else
  let a := hi E f * B
  let b := w*B
  let l := root a
  let r := root b
  let t := l+1-r
  let base := min f tau
  let j := if okRoot a l && okRoot b r then min base (hi t t (E-B)) else base
  if d > 0 && lo f (lo d d) ≥ hi E w then min j (hi (E-d) (f-lo w B d) (E-B)) else j
def ratio (x y : Nat) : Nat := if 26*y ≤ x then 26*B else lo x B y
def g (z : Nat) := lo (z+B/10) (z+B/10) z
structure Box where
  l : Nat
  h : Nat
  b : Nat
  c : Nat
  v : Nat
  w : Nat
deriving Repr

def localTest (ext : Bool) (x : Box) (p P m M U rev J d : Nat) : Bool :=
  let ⟨l,h,b,c,v,w⟩ := x
  let E := E ext
  let tau := tau ext
  if ext && l≥4*B/100 && b≥w+B/20 && 2*rev+16*B/100≤p && 2*J+16*B/100≤p &&
     2*(J+c-v)≤p && 2*current ext c v 0 ≤ p+lo (b-w) (49*B/1000) then true else
  if l<4*B/100 || h>B/10 || b<(if ext then 82 else 85)*B/100 || c>97*B/100 || v<(if ext then 49 else 57)*B/100 || w>85*B/100 ||
     lo b b < M || 2*rev+16*B/100>p || 2*J+16*B/100>p || p≤w+M || b<w+B/20 then false else
  let dl := lo b (p-w-M) M
  let du := hi c (P-v-m) m
  if dl≤B/1000 || du==0 || lo dl dl == 0 then false else
  let S := lo (B-w) (B+lo (b-w) B du) (B-b)
  let T := hi (B-v) (B+hi (c-v) B dl) (B-c)
  if S≤B || T≥7*B || lo b (lo S S) ≤ hi E w then false else
  let e := 24407*(B/1000)
  let K := hi (c-lo e v (hi T T)) B (e-B)
  let K1 := hi K (hi (B-v) (c-v) (B-c)) (lo dl dl)
  let loss := hi (2*K1) B m
  let gap := p/2-(c-v)
  let a := c+d
  let lowK := lo (b-hi E w (lo S S)) B (E-B)
  let lowK := lo lowK (lo (B-w) (b-w) (B-b)) (hi du du)
  let alpha := lo (lo (2*lowK) B M) (b-d)
  c-v ≤ p/2 && hi (max (B-alpha) (hi loss a-B)) J ≤ gap && hi loss (hi a (U-v)) ≤ gap &&
  hi loss (hi (P-v) (B-v)) ≤ gap && hi loss (hi M (U-v)) ≤ gap &&
  hi loss (hi (P-v-m) tau) ≤ gap

def step (ext : Bool) (x : Box) (p P m M r : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,d,prior =>
    let tau := tau ext
    let ⟨_,_,b,c,v,w⟩ := x
    let den := max (c+d) (hi c B (B-d))
    if den==0 || hi (2*tau) den < m then 2 else
    let improved := lo b b ≥ M
    let A := lo m B den-d
    let A := if improved then max A (lo m B c-d) else A
    if A==0 then 0 else
    let U := hi (P+(d+1)/2-v) B A
    let U := if improved ∧ 2*r ≥ B then min U (hi (P-v) B A) else U
    let U := min U prior
    if U<r then 3 else
    let W := v+lo A r
    let y := if b>w then b else v
    let z := if b>w then w else c
    if y>z && U≤y then 4 else
    let k := B+ratio (y-z) (U-y)
    let t := lo k (ratio (B-z) (B-y))
    let s := lo k (ratio y z)
    let rev := current ext w b (if v>c then t else 0)
    let C := max (current ext c v (if b>w then t else 0)) rev
    let J := max (current ext (B-v) (B-c) (if b>w then s else 0))
      (current ext (B-b) (B-w) (if v>c then s else 0))
    if 2*C<W then 5 else
    let k := max C J
    if 2*k<p then 6 else
    let used := lo p B k + if J>C && W>0 then lo (J-C) (lo W B C) J else 0
    if used>2*B then 7 else
    if localTest ext x p P m M U rev J d then 8 else
    let nxt := hi tau (2*B-used)
    let alt := if improved ∧ b>w ∧ 2*max J rev<p then
        let cost := max (U-v) (max (hi (hi M tau (lo b b)) U) (hi J p (p+2*J)))
        let extra := hi cost (2*(2*C-p)) p
        min U (hi c (P-v+extra) m)
      else U
    if nxt≥d && alt≥U then 0 else step ext x p P m M r fuel (min d nxt) alt

def verdict (ext : Bool) (x : Box) : Nat :=
  let tau := tau ext
  let p := 12*B/10+x.l
  if p>2*tau then 1 else
  let m := g (max x.l (min (B/10) x.h))
  let M := max (g x.h) (g x.l) + 1
  step ext x p (12*B/10+x.h) m M (max x.b x.v) 15 (2*tau-p) (100*B)

def split (x : Box) : Box × Box :=
  let a := x.h-x.l
  let b := x.c-x.b
  let c := x.w-x.v
  if 6*a ≥ max (2*b) c then
    ({x with h := x.l+a/2},{x with l := x.l+a/2})
  else if 2*b ≥ c then
    ({x with c := x.b+b/2},{x with b := x.b+b/2})
  else ({x with w := x.v+c/2},{x with v := x.v+c/2})

def visit (ext : Bool) : Nat → Box → Nat
  | 0,_ => 0
  | n+1,x =>
    if verdict ext x != 0 then 1 else
    let s := split x
    let a := visit ext n s.1
    if a==0 then 0 else
    let b := visit ext n s.2
    if b==0 then 0 else a+b
def allBox : Box := ⟨B/200,14*B/100,0,B,0,B⟩
end Large
