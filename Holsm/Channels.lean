module

public import Holsm.Periodic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {x y : Plane} {δ J : ℝ} {p q : AddChar G ℂ}

lemma mesh_sub (hp : p ∈ mesh d x δ) (hq : q ∈ mesh d y δ) :
    p-q ∈ mesh d (x-y) (2*δ) := by
  obtain ⟨a,ha,ha'⟩ := mesh_iff.mp hp
  obtain ⟨b,hb,hb'⟩ := mesh_iff.mp hq
  refine mesh_iff.mpr ⟨a-b,ha.sub hb,?_⟩
  rw [show a-b-(x-y) = (a-x)-(b-y) by abel,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ha' hb')

lemma mesh_neg (hp : p ∈ mesh d x δ) : -p ∈ mesh d (-x) δ := by
  obtain ⟨a,ha,ha'⟩ := mesh_iff.mp hp
  exact mesh_iff.mpr ⟨-a,ha.neg,by rw [neg_sub_neg,norm_sub_rev]; exact ha'⟩

lemma mesh_mono (hp : p ∈ mesh d x δ) {s : ℝ} (hs : δ ≤ s) : p ∈ mesh d x s := by
  obtain ⟨a,ha,ha'⟩ := mesh_iff.mp hp
  exact mesh_iff.mpr ⟨a,ha,ha'.trans hs⟩

lemma mesh_many (h : Grid d J) (x : Plane) (hδ : J/breadth d ≤ δ) (hu : δ ≤ 1) :
    (mesh d x δ).Nonempty := by
  have hj := h.jpos
  have hs := breadth_pos d
  have hv := vol_pos G
  have hp := (div_pos hj hs).trans_le hδ
  have hh : 0 < ((mesh d x δ).card:ℝ) := lt_of_lt_of_le (by positivity) (h.dual _ _ hδ hu)
  exact Finset.card_pos.mp (by exact_mod_cast hh)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Y : Op E} {A : AddChar G ℂ → Op E} {T : G → Op E}
  {a b M R rate err f e u D : ℝ} {k : AddChar G ℂ} {m n : ℕ} {v : E}

lemma Ladder.channels (h : Ladder H T A a b M R)
    (hr : 0 < rate) (he : 0 ≤ err) (hq : q ∈ mesh d y δ)
    (hp : ∀ p ∈ mesh d x δ, Boost Y (A p) rate err)
    (hs : ∀ p ∈ mesh d (y-x) (2*δ), Boost Y (A p) rate err) :
    ∃ P : (mesh d x δ) → Op E, Layer H Y T q P (2*a) (2*b) M (R^2) (rate^2) ((rate+R)*err) := by
  refine ⟨_,h.layer hr he q (fun i : mesh d x δ => i.val) (fun i => q-i.val) ?_ ?_
    (fun i => hp _ i.property) (fun i => hs _ (mesh_sub hq i.property))⟩
  · intro i j hij
    apply Subtype.ext
    change q-i.val = q-j.val at hij
    exact (sub_sub_cancel q i.val).symm.trans ((congrArg (q-·) hij).trans (sub_sub_cancel q j.val))
  · intro i; abel

lemma Ladder.pad (h : Ladder H T A a b M R)
    (hr : 0 < rate) (he : 0 ≤ err) (hp : Boost Y (A p) rate err)
    (hs : Boost Y (A (-p)) rate err) :
    ∃ P : Unit → Op E, Layer H Y T 0 P (2*a) (2*b) M (R^2) (rate^2) ((rate+R)*err) :=
  ⟨_,h.layer hr he 0 (fun _ : Unit => p) (fun _ => -p)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => add_neg_cancel _) (fun _ => hp) (fun _ => hs)⟩

omit [Fintype G] in
lemma start_low (hh : PositiveH H) (ht : ∀ z, Commute (T z) H)
    (hv : v ∈ momentum T k) (u : ℝ) :
    proj hh.1 (Iic u) v ∈ inWindow H T k (Icc 0 u) := by
  refine ⟨levels_of_orth hh.1 ?_,proj_momentum hh.1 ht _ hv⟩
  exact fun i hi => levels_orth hh.1 (proj_mem hh.1 (Iic u) _) (apply_basis hh.1 i)
    (fun he => hi ⟨hh.nonneg i,he⟩)

lemma start_tail (hh : PositiveH H) (hy : ‖Y‖ ≤ 1) (v : E) (hu : 0 < u) :
    ‖Y v‖^2 ≤ 2*‖Y (proj hh.1 (Iic u) v)‖^2 + 2*(energy H v/u) := by
  have he := score_project hh.1 (Iic u) hy (fun _ : Unit => v)
  simp only [score,powerSum,Fintype.sum_unique] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hu).mpr (proj_tail hh v)) zero_le_two))

lemma compare_power (h : Grid d J) (x : Plane) (hδ : J/breadth d ≤ δ) (hu : δ ≤ 1)
    {C : ℝ} (ht : C ≤ vol G^m) :
    C / ((mesh d x δ).card:ℝ)^(m+1) ≤ (J/δ^2)^(m+1)/vol G := by
  have hj := h.jpos
  have hs := breadth_pos d
  have hv := vol_pos G
  have hp := (div_pos hj hs).trans_le hδ
  have hh := h.dual x δ hδ hu
  calc
    _ ≤ vol G^m / (vol G*δ^2/J)^(m+1) := by
      gcongr
    _ = _ := by
      field_simp
      rw [← mul_pow,show (vol G*δ^2/J)*(J/δ^2) = vol G by field_simp,pow_succ]

end Holsm
