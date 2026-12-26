module

public import Holsm.Across

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Y : Op E} {A : AddChar G ℂ → Op E} {T : G → Op E}
    {a b M R rate err : ℝ} {κ : Type} [Fintype κ]

structure Ladder (H : Op E) (T : G → Op E) (A : AddChar G ℂ → Op E)
    (a b M R : ℝ) : Prop where
  herm : IsSelfAdjoint H
  pos : 0 < a
  band : a ≤ b
  cost : 0 ≤ R
  step : ∀ p, transfer H (A p) (Icc a b)
  momentum_step : ∀ p k, ∀ x ∈ momentum T k, A p x ∈ momentum T (k+p)
  adj : ∀ y ∈ levels H (Iic M), ∑ p, ‖star (A p) y‖^2 ≤ R * ‖y‖^2
  op : ∀ p, ∀ x ∈ levels H (Iic (M+b)), ‖A p x‖^2 ≤ R * ‖x‖^2

namespace Ladder

lemma back (h : Ladder H T A a b M R) (p : AddChar G ℂ)
    {y : E} (hy : y ∈ levels H (Iic M)) : star (A p) y ∈ levels H (Iic M) :=
  levels_mono H (Iic_subset_Iic.mpr (sub_le_self _ h.pos.le)) ((h.step p).down h.herm hy)

lemma first (h : Ladder H T A a b M R) (p : AddChar G ℂ)
    {x : E} (hx : x ∈ levels H (Iic M)) :
    A p x ∈ levels H (Iic (M+b)) :=
  (h.step p).maps (J:=Iic M) h.herm (fun _ hu _ ht => add_le_add hu ht.2) hx

lemma up (h : Ladder H T A a b M R) (p : AddChar G ℂ)
    {x : E} (hx : x ∈ levels H (Iic M)) :
    ‖A p x‖^2 ≤ R*‖x‖^2 :=
  h.op p _ (levels_mono H (Iic_subset_Iic.mpr
    (le_add_of_nonneg_right (h.pos.le.trans h.band))) hx)

lemma down (h : Ladder H T A a b M R) (p : AddChar G ℂ)
    {x : E} (hx : x ∈ levels H (Iic M)) :
    ‖star (A p) x‖^2 ≤ R*‖x‖^2 :=
  (Finset.single_le_sum (f:=fun j => ‖star (A j) x‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ p)).trans (h.adj _ hx)

lemma pair_bound (h : Ladder H T A a b M R) (p q : κ → AddChar G ℂ)
    (hq : Function.Injective q) (y : E) (hy : y ∈ levels H (Iic M)) :
    ∑ i, ‖star (A (q i)*A (p i)) y‖^2 ≤ R^2*‖y‖^2 := by
  classical
  have ht : ∑ i, ‖star (A (q i)) y‖^2 ≤ R*‖y‖^2 := by
    refine le_trans ?_ (h.adj _ hy)
    rw [← Finset.sum_image (f:=fun j => ‖star (A j) y‖^2) (g:=q) hq.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [star_mul,eval_mul]
  rw [sq R,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht h.cost)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.down _ (h.back _ hy)

lemma layer (h : Ladder H T A a b M R) (hr : 0 < rate) (he : 0 ≤ err)
    (k : AddChar G ℂ) (p q : κ → AddChar G ℂ)
    (hq : Function.Injective q) (hk : ∀ i, p i + q i = k)
    (hp : ∀ i, Boost Y (A (p i)) rate err) (hq' : ∀ i, Boost Y (A (q i)) rate err) :
    Layer H Y T k (fun i => A (q i)*A (p i)) (2*a) (2*b) M (R^2) (rate^2) ((rate+R)*err) := by
  refine ⟨?_,?_,?_,h.pair_bound p q hq,?_,?_⟩
  · intro i l u x hx
    rw [eval_mul,show l+2*a = l+a+a by ring,show u+2*b = u+b+b by ring]
    exact (h.step _).up h.herm ((h.step _).up h.herm hx)
  · intro i j x hx
    rw [eval_mul,← hk i,← add_assoc]
    exact h.momentum_step _ _ _ (h.momentum_step _ _ _ hx)
  · intro i y hy
    rw [star_mul,eval_mul]
    exact h.back _ (h.back _ hy)
  · intro i x hx
    rw [eval_mul,sq R,mul_assoc]
    exact (h.op _ _ (h.first _ hx)).trans (mul_le_mul_of_nonneg_left (h.up _ hx) h.cost)
  · intro i x hx
    rw [eval_mul]
    linear_combination rate * hp i x + hq' i (A (p i) x) + err * h.up (p i) hx

end Ladder

end Holsm
