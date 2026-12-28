/- dIHlHIb. AI-generated mathematics and code. No human review.
   The nonnegative scalar algebra used in PROOF §1. All statements
   quantify over the operations, including over the usual nonnegative
   reals. No approximation of a density or an exponential is used. -/
import Std
namespace Spectra

class PositiveCone (R : Type) extends Add R, Mul R, Zero R, OfNat R 1, LE R, LT R where
  addAssoc (a b c : R) : a+b+c=a+(b+c)
  addComm (a b : R) : a+b=b+a
  addZero (a : R) : a+0=a
  mulAssoc (a b c : R) : a*b*c=a*(b*c)
  mulComm (a b : R) : a*b=b*a
  mulZero (a : R) : a*0=0
  mulOne (a : R) : a*1=a
  dist (a b c : R) : a*(b+c)=a*b+a*c
  total (a b : R) : a≤b ∨ b≤a
  casesLe {a b : R} : a≤b → a=b ∨ a<b
  refl (a : R) : a≤a
  trans {a b c : R} : a≤b → b≤c → a≤c
  strict {a b c : R} : a<b → b≤c → a<c
  strict' {a b c : R} : a≤b → b<c → a<c
  weaken {a b : R} : a<b → a≤b
  asymm {a b : R} : a<b → b≤a → False
  diff {a b : R} : a≤b → ∃ c, b=a+c
  sumLe {a b : R} (c : R) : a≤b → a+c≤b+c
  sumLt {a b : R} (c : R) : a<b → a+c<b+c
  cancel {a b c : R} : a+c≤b+c → a≤b
  cancelLt {a b c : R} : a+c<b+c → a<b
  factor {a b : R} (c : R) : a≤b → a*c≤b*c
  strictFactor {a b c : R} : 0<c → a<b → a*c<b*c
  divide {a b c : R} : 0<c → a*c≤b*c → a≤b
  divideLt {a b c : R} : 0<c → a*c<b*c → a<b
  nonneg (a : R) : 0≤a
  unitPos : (0:R)<1

open PositiveCone
variable {R : Type} [PositiveCone R]

instance : Std.Associative (α:=R) (· + ·) := ⟨addAssoc⟩
instance : Std.Commutative (α:=R) (· + ·) := ⟨addComm⟩
instance : Std.Associative (α:=R) (· * ·) := ⟨mulAssoc⟩
instance : Std.Commutative (α:=R) (· * ·) := ⟨mulComm⟩

theorem distR (a b c : R) : (a+b)*c=a*c+b*c := by
  rw [mulComm,dist,mulComm c a,mulComm c b]
theorem mulPos {x y : R} (u : 0<x) (v : 0<y) : 0<x*y := by
  have h := strictFactor v u
  rw [mulComm 0,mulZero] at h
  exact h
theorem addLe {x y u v : R} (p : x≤y) (q : u≤v) : x+u≤y+v := by
  apply trans (sumLe _ p)
  rw [addComm y,addComm y]; exact sumLe _ q
theorem sqMono {x y : R} (h : x≤y) : x*x ≤ y*y := by
  apply trans (factor _ h)
  rw [mulComm y x]; exact factor _ h
theorem sqLt {x y : R} (p : 0<x) (h : x<y) : x*x < y*y := by
  apply strict (strictFactor p h)
  rw [mulComm y x]; exact factor _ (weaken h)
theorem cross (x y : R) : x*y+x*y≤x*x+y*y := by
  have aux (a b : R) (h : a≤b) : a*b+a*b≤a*a+b*b := by
    obtain ⟨d,rfl⟩ := diff h
    have t := sumLe (a*a+a*d+(a*a+a*d)) (nonneg (d*d))
    rw [addComm 0,addZero] at t
    simp only [dist,distR]
    rw [show a*a+(a*a+d*a+(a*d+d*d))=d*d+(a*a+a*d+(a*a+a*d)) by ac_rfl]
    exact t
  rcases total x y with h|h
  · exact aux _ _ h
  · rw [mulComm x y,addComm (x*x)];exact aux _ _ h

def sum (l : List R) (f : R → R) : R :=
  l.foldr (fun x s => f x + s) 0
theorem expand (l : List R) (f g : R → R) :
    sum l (fun x => f x+g x) = sum l f+sum l g := by
  induction l with
  | nil => exact (addZero _).symm
  | cons x l ih =>
    change f x+g x+sum l (fun x => f x+g x) = (f x+sum l f)+(g x+sum l g)
    rw [ih];ac_rfl
theorem linear (l : List R) (f : R → R) (a : R) :
    sum l (fun x => a*f x) = a*sum l f := by
  induction l with
  | nil => exact (mulZero _).symm
  | cons x l ih =>
    change a*f x+sum l (fun x => a*f x)=a*(f x+sum l f)
    rw [ih,dist]
theorem mono (l : List R) {f g : R → R} (le : ∀ x ∈ l, f x≤g x) : sum l f≤sum l g := by
  induction l with
  | nil => exact refl _
  | cons x l ih => exact addLe (le _ (by simp)) (ih fun y hy => le _ (by simp [hy]))

-- x = ut, a = 1+xK/B. After the exponential tilt the contribution
-- p(w) of one weight satisfies p(w)(1+xw)=xw. This is the tangent
-- inequality for the Jensen step, with denominators cleared.
theorem tangent (x w a p : R) (law : p*(1+x*w)=x*w) :
    a*(x*w)+a*(x*w) ≤ a*a*p+(x*w+x*x*(w*w)) := by
  have q := factor p (cross a (1+x*w))
  rw [distR,distR,
    show a*(1+x*w)*p=a*(x*w) by rw [mulAssoc,mulComm _ p,law],
    show (1+x*w)*(1+x*w)*p=x*w+x*x*(w*w) by
      rw [show (1+x*w)*(1+x*w)*p=(p*(1+x*w))*(1+x*w) by ac_rfl,law,dist,mulOne]
      ac_rfl] at q
  exact q

theorem tilted (l : List R) (x b K : R) (p : R → R)
    (mass : sum l id=K) (budget : sum l (fun w => w*w) ≤ b*K)
    (law : ∀ w ∈ l, p w*(1+x*w)=x*w) :
    x*K ≤ (1+x*b)*sum l p := by
  let a := 1+x*b
  have pa : 0<a := by
    have t := sumLe (1:R) (nonneg (x*b))
    rw [addComm 0,addZero,addComm _ (1:R)] at t
    exact strict unitPos t
  have q := mono l (fun w h => tangent x w a (p w) (law w h))
  have xy : sum l (fun w => x*w)=x*K := by rw [← mass];exact linear l id x
  rw [expand,expand,expand,linear l _ a,linear l p (a*a),linear l _ (x*x),xy] at q
  have cap : x*K+x*x*sum l (fun w => w*w) ≤ a*(x*K) := by
    have e := factor (x*x) budget
    rw [mulComm _ (x*x),mulComm (b*K)] at e
    unfold a; rw [distR,mulComm 1,mulOne]
    rw [show x*b*(x*K)=x*x*(b*K) by ac_rfl]; exact addLe (refl _) e
  have h := cancel (trans q (addLe (refl _) cap))
  apply divide pa
  rw [mulComm _ a,mulComm _ a]
  rw [mulAssoc a a] at h
  exact h

-- Weighted moments H_i=u^i G_i. The initial ratio propagates by
-- log-convexity, also when independent copies were added.
def LogConvex (H : Nat → R) :=
  ∀ i, H (i+1)*H (i+1) ≤ H (i+2)*H i

theorem propagate (H : Nat → R) (pos : ∀ i, 0<H i) (conv : LogConvex H)
    (eta : R) (start : eta*H 0 ≤ H 1) (i : Nat) : eta*H i ≤ H (i+1) := by
  induction i with
  | zero => exact start
  | succ i ih =>
    apply divide (pos i)
    rw [show eta*H (i+1)*H i=eta*H i*H (i+1) by ac_rfl]
    exact trans (factor _ ih) (conv i)

-- For k=j+1 and eta≥k+d with d²>k, the desired strict inequality
-- is (2k)H_{k-1} < k(k-1)H_{k-2}+H_k after clearing the positive scale.
theorem curvature (j k d eta g x y : R) (prev : k=j+1) (pg : 0<g)
    (gap : k<d*d) (threshold : k+d≤eta) (slope : eta*g≤x)
    (conv : x*x≤y*g) : k*x+k*x < k*j*g+y := by
  have base := trans (factor g threshold) slope
  rw [distR] at base
  obtain ⟨r,hr⟩ := diff base
  let w := d*g+r
  have hx : x=k*g+w := by rw [hr,addAssoc]
  have lo : d*g ≤ w := by
    have h := sumLe (d*g) (nonneg r)
    rw [addComm 0,addZero,addComm r] at h
    exact h
  have sq : k*g*g < w*w := by
    have h := strictFactor pg (strictFactor pg gap)
    rw [show d*d*g*g = d*g*(d*g) by ac_rfl] at h
    exact strict h (sqMono lo)
  have t : (k*x+k*x)*g+k*g*g < (k*g)*(k*g)+x*x := by
    rw [hx]
    simp only [dist,distR]
    have u := sumLt (k*g*(k*g)+k*g*(k*g)+k*g*w+w*(k*g)) sq
    rw [show k*g*g+(k*g*(k*g)+k*g*(k*g)+k*g*w+w*(k*g)) =
          (k*(k*g)*g+k*w*g+(k*(k*g)*g+k*w*g))+k*g*g by ac_rfl,
        show w*w+(k*g*(k*g)+k*g*(k*g)+k*g*w+w*(k*g)) =
          k*g*(k*g)+(k*g*(k*g)+w*(k*g)+(k*g*w+w*w)) by ac_rfl] at u
    exact u
  have u := strict t (addLe (refl _) conv)
  have eq : k*g*(k*g)+y*g=(k*j*g+y)*g+k*g*g := by
    rw [show k*g*(k*g)=k*k*g*g by ac_rfl,show k*k=k*j+k by
      calc
        _ = k*(j+1) := congrArg (fun t => k*t) prev
        _ = _ := by rw [dist,mulOne]]
    simp only [distR]; ac_rfl
  rw [eq] at u
  exact divideLt pg (cancelLt u)

-- Gain condition with eta=tK/(A+t b), b=K/B and uA≥1.
def GainSigns (H : Nat → R) (eta : R) :=
  ∀ (i : Nat) (k j d : R), k=j+1 → k<d*d → k+d≤eta →
    k*H i < H (i+1) ∧ k*H (i+1)+k*H (i+1) < k*j*H i+H (i+2)

theorem gainSigns (l : List R) (H : Nat → R) (p : R → R) (t u A b K eta : R)
    (rate : 1≤u*A) (eq : eta*(A+t*b)=t*K)
    (mass : sum l id=K) (budget : sum l (fun w => w*w)≤b*K)
    (law : ∀ w ∈ l, p w*(1+u*t*w)=u*t*w)
    (pos : ∀ i, 0<H i) (conv : LogConvex H) (first : sum l p * H 0 ≤ H 1) :
    GainSigns H eta := by
  have pq : 0 < 1+u*t*b := by
    have t := sumLe (1:R) (nonneg (u*t*b))
    rw [addComm 0,addZero,addComm _ (1:R)] at t
    exact strict unitPos t
  have cap : eta ≤ sum l p := by
    apply divide pq
    rw [mulComm (sum l p)]
    refine trans ?_ (tilted l (u*t) b K p mass budget law)
    have h := factor eta (sumLe (u*t*b) rate)
    rw [mulComm _ eta,show (u*A+u*t*b)*eta=eta*(A+t*b)*u by
      rw [distR,dist,distR];ac_rfl,eq] at h
    rw [show u*t*K=t*K*u by ac_rfl]; exact h
  intro i k j d prev gap bound
  have ratio := propagate H pos conv eta (trans (factor _ cap) first) i
  have kd : 0<d := by
    rcases total (1:R) d with h|h
    · exact strict unitPos h
    have h' := factor d h
    rw [mulComm 1,mulOne] at h'
    exact strict (strict' (nonneg k) gap) h'
  have small := sumLt k kd
  rw [addComm 0,addZero,addComm d] at small
  exact ⟨strict (strictFactor (pos i) (strict small bound)) ratio,
    curvature j k d eta _ _ _ prev (pos i) gap bound ratio (conv i)⟩

-- The exact strict square-root cutoff implies the two signs at every
-- positive integer order in range (j is k-1). No rounding of eta.
theorem strictCutoff (H : Nat → R) (K eta s : R) (signs : GainSigns H eta)
    (root : s*s=K+1+1) (strictGain : K+1+1+s<eta)
    (i : Nat) (k j : R) (step : k=j+1) (range : k≤K+1+1) :
    k*H i < H (i+1) ∧ k*H (i+1)+k*H (i+1) < k*j*H i+H (i+2) := by
  let M := K+1+1
  have lo : M≤M+s := by
    have h := sumLe M (nonneg s)
    rw [addComm 0,addZero,addComm s] at h
    exact h
  obtain ⟨d,hd⟩ := diff (trans lo (weaken strictGain))
  have cmp : s<d := by
    change M+s<eta at strictGain
    rw [hd,addComm M s,addComm M d] at strictGain
    exact cancelLt strictGain
  have gt : s*s<d*d := strict' (factor s (weaken cmp)) (by
    have h := strictFactor (strict' (nonneg s) cmp) cmp
    rw [mulComm s d] at h
    exact h)
  rw [root] at gt
  exact signs i k j d step (strict' range gt) (by rw [hd];exact sumLe _ range)

end Spectra
#print axioms Spectra.tilted
#print axioms Spectra.propagate
#print axioms Spectra.curvature
#print axioms Spectra.gainSigns
#print axioms Spectra.strictCutoff
