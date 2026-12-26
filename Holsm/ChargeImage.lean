module

public import Holsm.Momentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
lemma mem_imageN {N : ℤ} {x : G} : x ∈ imageN G N ↔ ∃ p, N • p = x := by
  simp only [imageN,AddMonoidHom.mem_range,AddMonoidHom.smul_apply,AddMonoidHom.id_apply]

lemma periodic_dvd (A : AddSubgroup G) (m : G → ℕ) (h : ∀ k z, z ∈ A → m k = m (k+z)) :
    Nat.card A ∣ ∑ k, m k := by
  classical
  let f : G → G ⧸ A := QuotientAddGroup.mk
  let _ : Fintype (G ⧸ A) := Fintype.ofFinite _
  rw [← Fintype.sum_fiberwise f m]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨x,rfl⟩ := (QuotientAddGroup.mk_surjective (s:=A)) q
  let Y := {y : G // f y = f x}
  have he (y : Y) : y.val - x ∈ A :=
    QuotientAddGroup.eq_iff_sub_mem.mp y.property
  let e : Y ≃ A := {
    toFun y := ⟨y.val-x,he y⟩
    invFun a := ⟨x+a.val,QuotientAddGroup.eq_iff_sub_mem.mpr (by simp)⟩
    left_inv y := by ext; simp
    right_inv a := by ext; simp
  }
  have hm (y : Y) : m y.val = m x := by
    simpa using (h x _ (he y)).symm
  change Nat.card A ∣ ∑ y : Y, m y.val
  simp only [hm,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    Nat.card_congr e]
  exact dvd_mul_right _ _

lemma count_divisibility {N : ℤ} (m : G → ℕ) (h : ∀ k p, m k = m (k+N • p)) :
    Nat.card (imageN G N) ∣ ∑ k, m k := by
  apply periodic_dvd
  intro k z hz
  obtain ⟨p,rfl⟩ := mem_imageN.mp hz
  exact h k p

lemma uniform_coprime {N : ℤ} (m : G → ℕ) (h : ∀ k p, m k = m (k+N • p))
    (hg : Int.gcd N (Fintype.card G) = 1) (k l : G) : m k = m l := by
  let V := (Fintype.card G : ℤ)
  let a := N.gcdA V
  let b := N.gcdB V
  have he : N*a + V*b = 1 := by
    rw [show N*a + V*b = _ from (Int.gcd_eq_gcd_ab N V).symm]
    simp [V,hg]
  have hb : (V*b) • (l-k) = (0:G) := by
    rw [mul_comm,mul_smul]
    simp only [V,natCast_zsmul,card_nsmul_eq_zero,smul_zero]
  have hp : N • (a • (l-k)) = l-k := by
    rw [← mul_smul,← add_zero ((N*a) • (l-k)),← hb,← add_smul,he,one_smul]
  simpa only [hp,add_sub_cancel] using h k (a • (l-k))

end Holsm
