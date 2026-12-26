module

public import Holsm.Channels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

section
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {x y : Plane} {δ J : ℝ} {p : AddChar G ℂ}
  {H Y : Op E} {A : AddChar G ℂ → Op E} {T : G → Op E}
  {a b M R rate err f e u D : ℝ} {k : AddChar G ℂ} {m n : ℕ} {v : E}

/-- A shell with at most V^m states cannot carry a fixed amount of
detectable weight after m+1 independently chosen momentum pairs. -/
lemma sparse_window (h : Ladder H T A a b M R) (hh : PositiveH H)
    (ht : ∀ z, Commute (T z) H) (hy : ‖Y‖ ≤ 1)
    (hr : 0 < rate) (he : 0 ≤ err) (hb : Budget (R^2) (rate^2) ((rate+R)*err) D)
    (hv : v ∈ momentum T k) (hv' : ‖v‖ ≤ 1)
    (hg : Grid d J) (hδ : J/breadth d ≤ δ) (hδ' : δ ≤ 1)
    (hq : ℕ → AddChar G ℂ) (hq' : ∀ i < m+1, hq i ∈ mesh d y δ)
    (hp : ∀ p ∈ mesh d x δ, Boost Y (A p) rate err)
    (hs : ∀ p ∈ mesh d (y-x) (2*δ), Boost Y (A p) rate err)
    (hn' : ∀ p ∈ mesh d (-x) δ, Boost Y (A p) rate err)
    (hu : 0 < u) (hf : f ≤ e) (hw : e+2*b < M) (hm : u+((m:ℝ)+1)*(2*b) ≤ e) (hn : e < n*(2*a))
    (hx : (countAt H T (k+∑ i ∈ Finset.range (m+1), hq i) (Ioo f M):ℝ) ≤ vol G^m) :
    ‖Y v‖^2 ≤ 2 * (D^(n+(m+1)) * ((rate+R)*err + (J/δ^2)^(m+1)/vol G)) +
      2*(energy H v/u) := by
  obtain ⟨p,ht'⟩ := mesh_many hg x hδ hδ'
  have : Nonempty (mesh d x δ) := ⟨⟨p,ht'⟩⟩
  obtain ⟨P,hP⟩ := h.pad hr he (hp p ht') (hn' _ (mesh_neg ht'))
  have hQ (i) (hi : i < m+1) := h.channels hr he (hq' i hi) hp hs
  let v' := proj hh.1 (Iic u) v
  have h₁ : ‖v'‖ ≤ 1 := (act_contract (proj_norm ..) v).trans hv'
  have h₂ : Restricted H T (fun _ : Unit => v') k 0 u := fun _ => start_low hh ht hv _
  have ha := h.pos
  have ha' := ha.trans_le h.band
  have hz := free_layers hh.1 ht hy hb hP (by linarith) hf hw (by positivity) (by positivity)
    hq hQ h₂ (bessel_single h₁ H M) zero_le_one (by simpa using hm) hn
  simp only [score,powerSum,Fintype.sum_unique,mul_one,Fintype.card_coe] at hz
  have hd := zero_le_one.trans hb.one
  refine (start_tail hh hy v hu).trans (add_le_add (mul_le_mul_of_nonneg_left
    (hz.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (compare_power hg x hδ hδ' hx))
      (by positivity))) zero_le_two) le_rfl)
  exact mul_le_of_le_one_right hb.loss (pow_le_one₀ (norm_nonneg _) h₁)

end

namespace BulkNet

variable {δ : ℝ}

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma ToPoint.nsmul (hp : N.ToPoint U p x) (n : ℕ) : N.ToPoint U (n • p) (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun i z => by
      simp [phase,pairing]⟩
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hp

lemma increments (hU : (U : Filter ℕ) ≤ atTop) (hp : N.ToPoint U p x) (m : ℕ)
    (hδ : 0 < δ) : ∀ᶠ i in (U : Filter ℕ), ∃ q : ℕ → AddChar (N.src i).G ℂ,
      (∑ j ∈ Finset.range (m+1), q j) = p i ∧
      ∀ j < m+1, q j ∈ mesh (N.src i).d (((m:ℝ)+1)⁻¹ • x) δ := by
  let z := ((m:ℝ)+1)⁻¹ • x
  obtain ⟨q,hq⟩ := N.mode_exists hU z
  have ht : x - m • z = z := by
    rw [sub_eq_iff_eq_add,add_comm,← succ_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    unfold z
    rw [smul_inv_smul₀ (by positivity)]
  have hh := hp.sub (hq.nsmul m)
  rw [ht] at hh
  filter_upwards [hq.mem hδ,hh.mem hδ] with i hi hi'
  refine ⟨fun j => if j = m then (p-m • q) i else q i,?_,?_⟩
  · rw [Finset.sum_range_succ,ite_eq_left rfl]
    have he : ∑ j ∈ Finset.range m, (if j = m then (p-m • q) i else q i) = m • q i := by
      rw [Finset.sum_congr rfl (g:=fun _ => q i) (fun j hj => ite_eq_right
        (Finset.mem_range.mp hj).ne),Finset.sum_const,Finset.card_range]
    rw [he,Pi.sub_apply,Pi.smul_apply]
    abel
  · intro j _
    dsimp only
    split
    · exact hi'
    · exact hi

end BulkNet

end Holsm
