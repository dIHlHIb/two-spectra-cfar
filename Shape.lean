/- dIHlHIb. AI-generated mathematics and code. No human review.
   Solving the active constraints once the one-exception shape is known. -/
import Signs
namespace Spectra
open PositiveCone
variable {R : Type} [PositiveCone R]

-- One value d and m copies of d+c. Multiplicities are embedded in R.
-- The identity is symmetric in the two values even when d is the larger.
theorem swapMul (a b c : R) : a*(b*c)=b*(a*c) := by ac_rfl

theorem variance (d b c m : R) (gap : b=d+c ∨ d=b+c) :
    (m+1)*(d*d+m*(b*b))=(d+m*b)*(d+m*b)+m*(c*c) := by
  rcases gap with h|h
  · subst b; simp only [dist,distR,mulOne,show ∀ x : R, 1*x=x from
      fun x => by rw [mulComm,mulOne],mulAssoc,mulComm,swapMul]; ac_rfl
  · subst d; simp only [dist,distR,mulOne,show ∀ x : R, 1*x=x from
      fun x => by rw [mulComm,mulOne],mulAssoc,mulComm,swapMul]; ac_rfl

-- m=P−1, P the number of positive reference entries, b the repeated
-- value, d the minimum. The active constraints force P=ceil(B).
theorem supportSize (m b d B K : R) (hd : 0<d) (h : d≤b)
    (mass : d+m*b=K) (active : B*(d*d+m*(b*b))=K*K) :
    m<B ∧ B≤m+1 ∧
      ∀ c, b=d+c → (m+1)*d+m*c=K ∧ B*(m*(c*c))+B*(K*K)=(m+1)*(K*K) := by
  let s := d*d+m*(b*b)
  have addLo (x y : R) : x≤x+y := by
    have u := sumLe x (nonneg y)
    rw [addComm 0,addZero,addComm y] at u
    exact u
  have ps : 0<s := strict (mulPos hd hd) (addLo _ _)
  have form (c) (e : b=d+c) : (m+1)*s=K*K+m*(c*c) := by
    unfold s;rw [variance d b c m (Or.inl e),mass]
  obtain ⟨c,hc⟩ := diff h
  refine ⟨?_,?_,?_⟩
  · apply divideLt ps
    change m*(d*d+m*(b*b)) < B*(d*d+m*(b*b))
    rw [active,← mass]
    have a := factor m (factor d h)
    have p := sumLt (b*d*m) (mulPos hd hd)
    rw [addComm 0,addZero] at p
    have u := sumLt (m*(m*(b*b))) (strict' a p)
    rw [dist m,mulComm m (d*d)]
    apply strict u
    rw [show (d+m*b)*(d+m*b) = d*d+b*d*m+m*(m*(b*b))+d*(m*b) by
      simp only [dist,distR]; ac_rfl]
    exact addLo _ _
  · apply divide ps
    rw [form c hc]
    change B*(d*d+m*(b*b)) ≤ _
    rw [active];exact addLo _ _
  · intro a ha
    constructor
    · rw [← mass,ha,distR,mulComm (1:R),mulOne,dist]; ac_rfl
    · rw [addComm,← dist,← form a ha,show B*((m+1)*s)=(m+1)*(B*s) by ac_rfl]
      unfold s;rw [active]

-- The gap is determined uniquely on the nonnegative branch.
theorem gapUnique (m B K c d : R) (hm : 0<m) (hb : 0<B)
    (hc : B*(m*(c*c))+B*(K*K)=(m+1)*(K*K))
    (hd : B*(m*(d*d))+B*(K*K)=(m+1)*(K*K)) :
    c≤d ∧ d≤c := by
  have aux (x y : R) (eq : B*(m*(x*x))+B*(K*K)=B*(m*(y*y))+B*(K*K)) : x≤y := by
    have h := cancel (show B*(m*(x*x))+B*(K*K)≤B*(m*(y*y))+B*(K*K) by rw [eq];exact refl _)
    rw [mulComm B,mulComm B] at h
    have s := divide hb h
    rw [mulComm m,mulComm m] at s
    have q := divide hm s
    rcases total x y with u|u
    · exact u
    rcases casesLe u with e|e
    · rw [e];exact refl _
    have px := strict' (nonneg y) e
    have l := strictFactor px e
    rw [mulComm y x] at l
    exact False.elim (asymm (strict' (factor y u) l) q)
  exact ⟨aux c d (hc.trans hd.symm),aux d c (hd.trans hc.symm)⟩

theorem cancelFactor {u v w : R} (pos : 0<w) (eq : u*w=v*w) : u=v := by
  have e : u≤v := divide pos (by rw [eq];exact refl _)
  have f : v≤u := divide pos (by rw [eq];exact refl _)
  rcases casesLe e with h|h
  · exact h
  · exact False.elim (asymm h f)

-- With m=K-1, let A be the exceptional value and a the common value.
-- The active test constraint determines c by K=L(1+m c²).
theorem testShape (m K A a c L : R) (pos : 0<K) (count : m+1=K)
    (gap : A=a+K*c) (mass : A+m*a=K) (active : L*(A*A+m*(a*a))=K*K) :
    a+c=1 ∧ A=1+m*c ∧ K=L*(1+m*(c*c)) := by
  have av : a+c=1 := by
    apply cancelFactor pos
    rw [mulComm (1:R),mulOne]
    calc
      _ = a+K*c+m*a := by
        rw [distR,show a*K=a+m*a by
          rw [← count,dist,mulOne,mulComm a m,addComm]];ac_rfl
      _ = K := by rw [← gap,mass]
  have ex : A=1+m*c := by
    rw [gap,← count,distR,mulComm (1:R),mulOne,addComm (m*c),← addAssoc,av]
  refine ⟨av,ex,cancelFactor (mulPos pos pos) ?_⟩
  have v := variance A a (K*c) m (Or.inr gap)
  rw [count,mass] at v
  calc
    _ = L*(K*(A*A+m*(a*a))) := by
      rw [show L*(K*(A*A+m*(a*a)))=K*(L*(A*A+m*(a*a))) by ac_rfl,active]
    _ = _ := by
      rw [v,mulAssoc L (1+m*(c*c)),distR,mulComm (1:R),mulOne];ac_rfl

end Spectra
#print axioms Spectra.supportSize
#print axioms Spectra.gapUnique
#print axioms Spectra.testShape
