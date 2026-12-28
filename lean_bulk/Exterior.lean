import Tensor
namespace Tensor
set_option maxRecDepth 4096
set_option maxHeartbeats 0
structure Core where
  z : Nat
  b : Nat
  v : Nat
def oneAxis (a d c : Nat) : Bool :=
  (c-10^41)*(100*2^100) ≤ 10^49*a && 10^49*(a+d) ≤ (c+10^41)*(100*2^100)
def contained (b : Box) (c : Core) : Bool :=
  oneAxis b.z b.dz c.z && oneAxis b.b b.db c.b && oneAxis b.v b.dv c.v
def outside (th : Bool) (c : Core) : Nat → Box → Array T → Nat
  | 0,_,_ => 0
  | n+1,b,w =>
    if out b || contained b c || good th w then 1 else
    let j := (300-n)%3
    let p := cut b j
    let a := outside th c n p.1 (half w j false)
    if a==0 then 0 else
    let d := outside th c n p.2 (half w j true)
    if d==0 then 0 else a+d
def exterior (h C : Int) (c : Core) := outside false c 300 first (start.map (init h C))
def exterior98 (c : Core) : Nat :=
  let h : Int := 24975895628249499452332586
  outside true c 300 first (start.map (fun t => ⟨(h-V)*t.u-25*(V*t.x+h*t.y),0,0,0⟩))
def center0 : Core := ⟨691452483351264385250695072427092161500000000000,9163505573347482922648928304863647594000000000000,7395886778312040131039485230216199471000000000000⟩
theorem outside0 : exterior 24413481 68166071085649544176375 center0 = 835 := by native_decide
#print axioms outside0
def center1 : Core := ⟨715963006883276543646223271701932311400000000000,9224412146003189727778944136876081885000000000000,7628541603109589438459831552281299858000000000000⟩
theorem outside1 : exterior 25000000 70416259115632666412460 center1 = 816 := by native_decide
#print axioms outside1
def center2 : Core := ⟨720190367416821622294930138005423443500000000000,9233586365354129706849922315852564859000000000000,7663707495863899940249203739289962057000000000000⟩
theorem outside2 : exterior 25100100 70788659946193603709292 center2 = 824 := by native_decide
#print axioms outside2
def center3 : Core := ⟨724434908277933162614074965155345887300000000000,9242466308731918276572744308560167805000000000000,7697789120978345783233519514185389740000000000000⟩
theorem outside3 : exterior 25200400 71158549021956104554442 center3 = 811 := by native_decide
#print axioms outside3
def center98 : Core := ⟨714946506735257363696987910946294612746531338359,9222154696314790521141785350184783049503446967920,7619894925780537248121939546505184848760812888070⟩
theorem outside98 : exterior98 center98 = 774 := by native_decide
#print axioms outside98
end Tensor
