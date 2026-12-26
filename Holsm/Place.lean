module

public import Holsm.Box

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}

lemma translate_load {D : ℝ} (A : s.G → ℝ) (ha : ∀ i, 0 ≤ A i)
    {z : s.G} (hz : sep s.d z 0 ≤ D) :
    ∑ i ∈ s.core D, A i ≤ ∑ j ∈ s.inside, A (j+z) := by
  let g := (Equiv.subRight z).toEmbedding
  have hs : (s.core D).map g ⊆ s.inside := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    apply Source.core_iff.mp hi
    change sep s.d i (i-z) ≤ D
    rw [sep,sub_sub_cancel]
    -- The center is shifted by +z, so its preimage lies at -z.
    simpa [sep] using hz
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ha _))
  rw [Finset.sum_map]
  simp [g]

lemma common_anchor (p : b.Physical J) {J' : ℝ} (v : Realized s J')
    (hg : Chart b.d s.d f (b.radius J)) (h1 : 1 ≤ b.radius J)
    (A : s.G → ℝ) (ha : ∀ i, 0 ≤ A i) {t : ℝ} (ht : 0 < t)
    (hl : vol s.G * t ≤ ∑ y ∈ s.core (b.radius J), A y) :
    ∃ x ∈ s.inside, vol b.G/J^3 * t ≤ ∑ z ∈ b.centers J, A (x+f z) := by
  classical
  have hj := p.jpos
  have hv := vol_pos b.G
  let S := b.centers J
  let B (x : s.G) (z : b.G) := if x ∈ s.inside then A (x+f z) else 0
  have hb (z : b.G) (hz : z ∈ S) : vol s.G*t ≤ ∑ x, B x z := by
    simp only [B,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    have he := hg.offset p.micro.grid p.radius_pos.le hz
    rw [v.micro.grid.sep_symm] at he
    exact hl.trans (translate_load A ha he)
  have hd : ∑ _ : s.G, vol b.G/J^3*t ≤ ∑ x, ∑ z ∈ S, B x z := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.sum_le_sum hb)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change vol s.G * _ ≤ _
    rw [← mul_assoc,mul_comm (vol s.G),mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.many h1) (mul_nonneg (vol_pos s.G).le ht.le)
  by_contra! h
  apply (not_lt.mpr hd)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro x _
  by_cases hx : x ∈ s.inside
  · simp only [B,ite_eq_left hx,S]; exact h x hx
  simp only [B,ite_eq_right hx,Finset.sum_const_zero]
  positivity

lemma locate (p : b.Physical J) (a : b.Fits N J) (w : Band ε)
    (h : N.Bright w α c r₀) (hc : 0 < c) (hr : r ∈ Ioc (0:ℝ) r₀)
    (hs : r₀ ≤ 1) (hd : 1/r ≤ b.radius J) :
    ∃ (i : ℕ) (f : b.G → (N.src i).G) (x : (N.src i).G) (φ : Op b.E →⋆ₐ[ℂ] Op (N.src i).E),
      b.Seam (N.src i) J φ ∧ Chart b.d (N.src i).d f (b.radius J) ∧
      (∀ j ∈ patch b.d 0 (2*b.radius J), φ (b.n j) = (N.src i).n (x+f j)) ∧
      vol b.G/J^3 * (c*r) ≤ ∑ z ∈ b.centers J, N.power r α w i (x+f z) := by
  obtain ⟨i,⟨f,hf,hh⟩,hi⟩ := (a.and (h r hr _ hd)).exists
  have hp := hr.1
  have h₁ := (one_le_div hp).mpr (hr.2.trans hs) |>.trans hd
  obtain ⟨x,hx,hl⟩ := common_anchor p (N.valid i) hf h₁ _ (fun _ => sq_nonneg _)
    (mul_pos hc hp) hi
  obtain ⟨φ,hφ,he⟩ := hh x hx
  exact ⟨i,f,x,φ,hφ,hf,he,hl⟩

end Box

end Holsm
