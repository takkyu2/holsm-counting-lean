module

public import Holsm.Seams
public import Holsm.Motion

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {P : Op E} {b g u t T : ℝ} {k : ℕ}

/-- Sum of the spectral and spatial errors, uniform up to a full turn. -/
def flowError (J V L T : ℝ) (k : ℕ) :=
  (2*(V*J/2^k) + 2*tailBound J V L (k*T)) * (2*Real.pi)

def flux (h n : G → Op E) (L : ℝ) (s : G → ℝ) (T : ℝ) (k : ℕ) (t : ℝ) :=
  rot (ramp n L s) t * sideU h n L s T k 0 t

namespace LocalTerms

variable (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s) (hl : 64*J ≤ L)
include a

lemma side_unit (L : ℝ) (s : G → ℝ) (T : ℝ) (k : ℕ) (t u : ℝ) :
    sideU h n L s T k u t ∈ unitary (Op E) :=
  rotated_mem (onSet_star a.herm _) (onSet_star a.hermQ _) _ _ _

lemma other_unit (L : ℝ) (s : G → ℝ) (T : ℝ) (k : ℕ) (t : ℝ) :
    sideZ h n L s T k t ∈ unitary (Op E) :=
  rotated_mem (onSet_star a.herm _) (onSet_star a.hermQ _) _ _ _

include w hl

lemma separated (T : ℝ) (k : ℕ) (t : ℝ) :
    Commute (sideZ h n L s T k t)
      (star (sideU h n L s T k 0 t) * (∑ i, h i) * sideU h n L s T k 0 t - ∑ i, h i) := by
  have hL : 0 < L := by linarith [a.pos]
  have h₀ : (0:ℝ) ∈ Icc 0 (L/32) := ⟨le_rfl,by positivity⟩
  refine separate_energy (a.side_unit ..) (a.sides_comm w hl h₀ T k t) h (fun i => ?_)
  by_cases hi : s i ≤ 7*L/32 ∨ 3*L/4 ≤ s i
  · have he (m : G) (hm : L/4 ≤ s m ∧ s m ≤ 5*L/8) : m ∉ nb i := by
      intro hn
      rcases w.range i m hn with hr|hr|hr
      · rcases hi with hi|hi <;> linarith [hm.1,hm.2,(abs_le.mp hr).1,(abs_le.mp hr).2]
      · linarith [hm.2,(w.box i).1]
      · linarith [hm.1,(w.box i).2]
    right
    apply Commute.symm
    apply rotated_comm
    · exact onSet_comm fun m hm => a.localH i m (he m ⟨by linarith [hm.1],hm.2.le⟩)
    · exact onSet_comm fun m hm => a.localQ i m (he m ⟨hm.1,by linarith [hm.2]⟩)
  · push Not at hi
    have he (m : G) (hm : s m ≤ 3*L/16 ∨ 7*L/8 ≤ s m) : m ∉ nb i := by
      intro hn
      rcases w.range i m hn with hr|hr|hr
      · rcases hm with hm|hm <;> linarith [hi.1,hi.2,(abs_le.mp hr).1,(abs_le.mp hr).2]
      · linarith [hi.1,(w.box m).2]
      · linarith [hi.2,(w.box m).1]
    left
    apply Commute.symm
    apply rotated_comm
    · apply onSet_comm
      intro m hm
      apply a.localH i m
      apply he
      rcases hm with h₁|h₁
      · left;linarith
      · right;linarith
    · exact onSet_comm fun m hm => a.localQ i m (he m (Or.inl (by linarith [hm.2])))

variable (hc : Cut (∑ i, h i) P b g) (hT : 0 < T) (hg : 4 ≤ T*g)
include hc hT hg

lemma pair_motion (hu : u ∈ Icc 0 (L/32)) (k : ℕ) (ht : t ∈ Icc 0 (2*Real.pi)) :
    ‖moved (sideU h n L s T k u t * sideZ h n L s T k t) P -
      moved (rot (SCharge n L s u) t) P‖ ≤ flowError J (Fintype.card G) L T k := by
  rw [← a.usplit w hl hu T hT]
  have h₁ := hc.small hT hg (onSet_star a.hermQ (fun i => strip L u (s i))) k
  have h₂ := a.restrict_average w hl hu hT k
  have h₃ := onSet_norm a.boundQ (fun i => strip L u (s i))
  let V : ℝ := Fintype.card G
  let Y := smear T (Complex.I • (∑ i, h i)) (SCharge n L s u) k
  let ε := 2*(V*J/2^k) + 2*tailBound J V L (k*T)
  have he : 0 ≤ ε := by
    have := a.pos
    unfold ε tailBound V; positivity
  refine le_trans (b:=ε*t) ?_ (mul_le_mul_of_nonneg_left ht.2 he)
  refine moved_bound (Y:=Y) hc.proj (onSet_star a.herm _) (onSet_star a.hermQ _) ht.1 ?_
  apply add_le_add
  · exact h₁.trans (by unfold V; gcongr)
  · exact mul_le_mul_of_nonneg_left h₂ (by norm_num)

lemma end_comm (k : ℕ) :
    ‖bracket P (sideU h n L s T k 0 (2*Real.pi) * sideZ h n L s T k (2*Real.pi))‖ ≤
      flowError J (Fintype.card G) L T k := by
  have hL : 0 < L := by linarith [a.pos]
  have he := a.pair_motion w hl hc hT hg (u:=0) ⟨le_rfl,by positivity⟩ k
    (t:=2*Real.pi) ⟨by positivity,le_rfl⟩
  have hp : moved (rot (SCharge n L s 0) (2*Real.pi)) P = P := by
    rw [moved,SCharge,a.q_integer,star_one,one_mul,mul_one]
  rwa [hp,moved_eq (mul_mem (a.side_unit ..) (a.other_unit ..))] at he

end LocalTerms

end Holsm
