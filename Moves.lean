/- dIHlHIb. AI-generated mathematics and code. No human review. -/
import Core
import Signs

namespace Spectra
open PositiveCone
variable {R I : Type} [PositiveCone R]

-- Outside scalar facts. The second is the positive root of s²+ds=e.
structure Continuum (R : Type) [PositiveCone R] : Prop where
  dense : ∀ x : R, 0<x → ∃ a, 0<a ∧ a<x
  quadratic : ∀ d e : R, 0<e → ∃ s, 0<s ∧ s*(d+s)=e

def Same (x y z i j k : R) :=
  i+j+k=x+y+z ∧ i*i+j*j+k*k=x*x+y*y+z*z

def Improvements (R : Type) [PositiveCone R] :=
  (∀ x y z : R, x<y → y≤z → ∃ i j k, Same x y z i j k ∧ x*y*z<i*j*k) ∧
  (∀ x y z : R, 0<x → x≤y → y<z → ∃ i j k, Same x y z i j k ∧ i*j*k<x*y*z)

theorem growBy {x : R} (p : 0<x) (y : R) : y<y+x := by
  have h := sumLt y p
  rw [addComm 0,addZero,addComm x] at h
  exact h

theorem nondec (x y : R) : x≤x+y := by
  have h := sumLe x (nonneg y)
  rw [addComm 0,addZero,addComm y] at h
  exact h

theorem strictDiff {x y : R} (h : x<y) : ∃ z, 0<z ∧ y=x+z := by
  obtain ⟨z,rfl⟩ := diff (weaken h)
  exact ⟨z,cancelLt (c:=x) (by rw [addComm 0,addZero,addComm z];exact h),rfl⟩

theorem eqCancel {a b c : R} (h : a+c=b+c) : a=b := by
  have p : a≤b := cancel (c:=c) (by rw [h];exact refl _)
  have q : b≤a := cancel (c:=c) (by rw [h];exact refl _)
  rcases casesLe p with e|e
  · exact e
  · exact False.elim (asymm e q)

-- Move s from l to h. The product drops by exactly a*b.
theorem spread (real : Continuum R) (l h a b : R)
    (pa : 0<a) (pb : 0<b) (lo : a≤l) (hi : l+b≤h) :
    ∃ u v, u+v=l+h ∧ u*v+a*b=l*h := by
  obtain ⟨d,hd⟩ := diff (trans (nondec l b) hi)
  have bd : b≤d := by
    rw [hd,addComm l b,addComm l d] at hi
    exact cancel hi
  obtain ⟨s,ps,hs⟩ := real.quadratic d (a*b) (mulPos pa pb)
  have sa : s<a := by
    have e : b<d+s := strict' bd (growBy ps d)
    have p := strictFactor ps e
    rw [mulComm _ s,mulComm (d+s),hs] at p
    exact divideLt pb p
  obtain ⟨u,hu⟩ := diff (trans (weaken sa) lo)
  refine ⟨u,h+s,by rw [hu];ac_rfl,?_⟩
  rw [← hs,hd,hu]
  simp only [dist,distR];ac_rfl

-- Smoothing one pair gains e in product. Spend exactly e spreading
-- another pair. The change in triple product has sign w-m.
theorem balance (x y w m q u v e : R)
    (pair : m+q=x+y) (gain : m*q=x*y+e) (mass : u+v=q+w) (pay : u*v+e=q*w) :
    Same x y w m u v ∧ m*u*v+e*m=x*y*w+e*w := by
  have sum : m+u+v=x+y+w := by rw [addAssoc,mass,← addAssoc,pair]
  have pairSum : m*u+m*v+u*v=x*y+x*w+y*w := by
    rw [← dist m, mass,dist m,gain,addAssoc (x*y+e),addAssoc (x*y)]
    rw [show e+(m*w+u*v)=m*w+(u*v+e) by ac_rfl,pay,← distR,pair,distR,addAssoc]
  have ident (a b c : R) :
      (a+b+c)*(a+b+c)=a*a+b*b+c*c+((a*b+a*c+b*c)+(a*b+a*c+b*c)) := by
    simp only [dist,distR];ac_rfl
  have eq := congrArg (fun p => p*p) sum
  dsimp only at eq
  rw [ident,ident x,pairSum] at eq
  refine ⟨⟨sum,eqCancel eq⟩,?_⟩
  rw [mulAssoc m u v,mulComm e m,← dist,pay,← mulAssoc,gain,distR]

theorem splitGap (real : Continuum R) (x y bound : R)
    (p : x<y) (pos : 0<bound) :
    ∃ a b, 0<a ∧ 0<b ∧ a<bound ∧ y=x+a+b := by
  obtain ⟨t,pt,ht⟩ := strictDiff p
  have choose : ∃ a, 0<a ∧ a<bound ∧ a<t := by
    rcases total t bound with h|h
    · obtain ⟨a,pa,ha⟩ := real.dense _ pt
      exact ⟨a,pa,strict ha h,ha⟩
    obtain ⟨a,pa,ha⟩ := real.dense _ pos
    exact ⟨a,pa,ha,strict ha h⟩
  obtain ⟨a,pa,ha,at'⟩ := choose
  obtain ⟨b,pb,eq⟩ := strictDiff at'
  exact ⟨a,b,pa,pb,ha,by rw [ht,eq,addAssoc]⟩

theorem improvements (real : Continuum R) : Improvements R := by
  constructor
  · intro x y z xy yz
    obtain ⟨a,b,pa,pb,_,hy⟩ := splitGap real x y 1 xy unitPos
    obtain ⟨u,v,h,p⟩ := spread real (x+a) z a b pa pb
      (by rw [addComm];exact nondec _ _) (by rw [← hy];exact yz)
    obtain ⟨same,prod⟩ := balance x y z (x+b) (x+a) u v (a*b)
      (by rw [hy];ac_rfl) (by rw [hy];simp only [dist,distR];ac_rfl) h p
    have lt : x+b<z := strict (by rw [hy,show x+a+b=x+b+a by ac_rfl];exact growBy pa _) yz
    have g := strictFactor (mulPos pa pb) lt
    rw [mulComm _ (a*b),mulComm z] at g
    refine ⟨_,_,_,same,cancelLt (c:=a*b*(x+b)) ?_⟩
    rw [prod,addComm (x*y*z),addComm (x*y*z)]
    exact sumLt _ g
  · intro x y z px xy yz
    obtain ⟨a,b,pa,pb,ax,hz⟩ := splitGap real y z x yz px
    obtain ⟨u,v,h,p⟩ := spread real x (y+b) a b pa pb (weaken ax) (sumLe b xy)
    rw [addComm x] at h
    rw [mulComm x] at p
    obtain ⟨same,prod⟩ := balance y z x (y+a) (y+b) u v (a*b)
      (by rw [hz];ac_rfl) (by rw [hz];simp only [dist,distR];ac_rfl) h p
    have lt : x<y+a := strict' xy (growBy pa _)
    have g := strictFactor (mulPos pa pb) lt
    rw [mulComm x,mulComm (y+a)] at g
    refine ⟨y+a,u,v,⟨same.1.trans (by ac_rfl),same.2.trans (by ac_rfl)⟩,?_⟩
    apply cancelLt (c:=a*b*(y+a))
    rw [prod,show x*y*z=y*z*x by ac_rfl,addComm (y*z*x),addComm (y*z*x)]
    exact sumLt _ g

-- The analogous move on a pair rules out slack in the square budget
-- whenever there are two positive entries.
theorem pairMove (real : Continuum R) (x y slack : R)
    (px : 0<x) (le : x≤y) (ps : 0<slack) :
    ∃ a b : R, a+b=x+y ∧ a*a+b*b<x*x+y*y+slack ∧ a*b<x*y := by
  obtain ⟨s,hs,h⟩ := real.dense _ ps
  obtain ⟨t,pt,ht⟩ := strictDiff h
  have small (u v : R) (hu : 0<u) (hv : 0<v) : ∃ e, 0<e ∧ e<u ∧ e<v := by
    rcases total u v with p|p
    · obtain ⟨e,pe,q⟩ := real.dense _ hu;exact ⟨e,pe,q,strict q p⟩
    obtain ⟨e,pe,q⟩ := real.dense _ hv;exact ⟨e,pe,strict q p,q⟩
  obtain ⟨w,pw,ws,wt⟩ := small s t hs pt
  obtain ⟨e,pe,ew,below⟩ := small w (x*y) pw (mulPos px (strict px le))
  have fee : e+e<slack := by
    rw [ht]
    apply strict (sumLt _ (strict ew (weaken ws)))
    exact addLe (refl _) (weaken (strict ew (weaken wt)))
  obtain ⟨d,hd⟩ := diff le
  obtain ⟨j,pj,eq⟩ := real.quadratic d e pe
  have jx : j<x := by
    rcases total j x with q|q
    · rcases casesLe q with q|q
      · subst j
        rw [← eq,addComm d,← hd] at below
        exact False.elim (asymm below (refl _))
      exact q
    have q' : y≤d+j := by rw [hd,addComm d j];exact sumLe _ q
    have z : x*y≤j*(d+j) := PositiveCone.trans (factor y q) (by
      rw [mulComm j y,mulComm j (d+j)];exact factor j q')
    rw [eq] at z
    exact False.elim (asymm below z)
  obtain ⟨a,ha⟩ := diff (weaken jx)
  have prod : a*(y+j)+e=x*y := by rw [← eq,hd,ha];simp only [dist,distR];ac_rfl
  have sq : a*a+(y+j)*(y+j)=x*x+y*y+(e+e) := by
    rw [← eq,hd,ha];simp only [dist,distR];ac_rfl
  refine ⟨a,y+j,by rw [ha];ac_rfl,?_,?_⟩
  · rw [sq,addComm _ (e+e),addComm _ slack]; exact sumLt _ fee
  · rw [← prod];exact growBy pe _

-- The analytic interface is a strict comparison of tail probabilities
-- for ordered triples with fixed first two moments. 'changed' evaluates
-- the tail with all other coordinates left in place.
def Best (v : I → R) (old : R) (changed : I → I → I → R → R → R → R) :=
  ∀ i j k, i≠j → i≠k → j≠k → ∀ a b c, Same (v i) (v j) (v k) a b c →
    changed i j k a b c ≤ old
def Variation (v : I → R) (old : R) (changed : I → I → I → R → R → R → R)
    (lt : R → R → Prop) :=
  ∀ i j k, i≠j → i≠k → j≠k → ∀ a b c, Same (v i) (v j) (v k) a b c →
    lt (v i*v j*v k) (a*b*c) → old < changed i j k a b c

theorem trichotomy (x y : R) : x<y ∨ x=y ∨ y<x := by
  rcases total x y with h|h
  · rcases casesLe h with e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
  rcases casesLe h with e|e
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inr e)

theorem testExtremum (real : Continuum R) (v : I → R) (old : R)
    (changed : I → I → I → R → R → R → R)
    (indices : List I) (cover : ∀ i, i ∈ indices) (start : I)
    (best : Best v old changed) (variation : Variation v old changed (· < ·)) :
    ∃ p, (∀ i, ¬v p < v i) ∧ ∀ i j, i≠p → j≠p → v i=v j := by
  apply one_exception (· < ·) v (fun _ _ _ h g => strict h (weaken g))
    (fun _ h => asymm h (refl _)) trichotomy indices cover start
  have move (i j k) (ij : i≠j) (ik : i≠k) (jk : j≠k) (l : v i<v j) (u : v j≤v k) : False := by
    obtain ⟨a,b,c,m,q⟩ := (improvements real).1 _ _ _ l u
    exact asymm (variation i j k ij ik jk a b c m q) (best i j k ij ik jk a b c m)
  intro i j k ij ik jk l r
  rcases total (v j) (v k) with h|h
  · exact move i j k ij ik jk l h
  · exact move i k j ik ij (Ne.symm jk) r h

theorem referenceExtremum (real : Continuum R) (v : I → R) (old : R)
    (changed : I → I → I → R → R → R → R)
    (indices : List I) (cover : ∀ i, i ∈ indices) (start : I) (pos : ∀ i, 0<v i)
    (best : Best v old changed) (variation : Variation v old changed (fun x y => y<x)) :
    ∃ p, (∀ i, ¬v i < v p) ∧ ∀ i j, i≠p → j≠p → v i=v j := by
  apply reference (· < ·) v (fun _ _ _ h g => strict h (weaken g))
    (fun _ h => asymm h (refl _)) trichotomy indices cover start
  have move (i j k) (ij : i≠j) (ik : i≠k) (jk : j≠k) (l : v i≤v j) (u : v j<v k) : False := by
    obtain ⟨a,b,c,m,q⟩ := (improvements real).2 _ _ _ (pos i) l u
    exact asymm (variation i j k ij ik jk a b c m q) (best i j k ij ik jk a b c m)
  intro i j k ij ik jk l r
  rcases total (v j) (v k) with h|h
  · exact move j k i jk (Ne.symm ij) (Ne.symm ik) h r
  · exact move k j i (Ne.symm jk) (Ne.symm ik) (Ne.symm ij) h l

end Spectra
#print axioms Spectra.improvements
#print axioms Spectra.pairMove
#print axioms Spectra.testExtremum
#print axioms Spectra.referenceExtremum
