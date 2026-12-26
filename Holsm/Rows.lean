module

public import Holsm.Nearest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}

lemma rank_mono (t : Site) (h : rankSite u ≤ rankSite (u+t))
    (hh : quadraticRadius (u+t)-quadraticRadius u ≤ quadraticRadius (v+t)-quadraticRadius v) :
    rankSite v ≤ rankSite (v+t) := by
  rw [rank_le] at h ⊢
  rcases h with h|⟨he,hl⟩
  · left; linarith
  by_cases hx : quadraticRadius v < quadraticRadius (v+t)
  · exact Or.inl hx
  refine Or.inr ⟨by linarith,?_⟩
  simp only [Prod.fst_add,Prod.snd_add] at hl ⊢
  omega

lemma straight {a b c z : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    (a+z)^2-a^2 ≤ (b+z)^2-b^2 ∨ (c+z)^2-c^2 ≤ (b+z)^2-b^2 := by
  rcases le_total 0 z with h|h
  · left; nlinarith
  · right; nlinarith

namespace Nearest

lemma segment (a : Nearest q l) (hu : u ∈ region l) (hv : v ∈ region l)
    (h₁ : u ≤ w) (h₂ : w ≤ v) (h : u.1 = v.1 ∨ u.2 = v.2) : w ∈ region l := by
  rw [a.criterion] at hu hv ⊢
  intro z hz
  have hh : quadraticRadius (u+z)-quadraticRadius u ≤ quadraticRadius (w+z)-quadraticRadius w ∨
      quadraticRadius (v+z)-quadraticRadius v ≤ quadraticRadius (w+z)-quadraticRadius w := by
    simp only [quadraticRadius,Prod.fst_add,Prod.snd_add,Int.cast_add]
    rcases h with he|he
    · have hx := le_antisymm h₁.1 (h₂.1.trans_eq he.symm)
      rw [← he,hx]
      rcases straight (z:=(z.2:ℝ)) (Int.cast_le.mpr h₁.2)
        (Int.cast_le.mpr h₂.2) with ht|ht
      · left; linarith
      · right; linarith
    · have hx := le_antisymm h₁.2 (h₂.2.trans_eq he.symm)
      rw [← he,hx]
      rcases straight (z:=(z.1:ℝ)) (Int.cast_le.mpr h₁.1)
        (Int.cast_le.mpr h₂.1) with ht|ht
      · left; linarith
      · right; linarith
  exact hh.elim (rank_mono z (hu _ hz)) (rank_mono z (hv _ hz))

/-- Rectangular hull of four known sites, without assuming a rectangular
period lattice. -/
lemma rectangle (a : Nearest q l) {r : ℤ} (z : Site)
    (h : ∀ i ∈ ({-r,r} : Finset ℤ), ∀ j ∈ ({-r,r} : Finset ℤ), z+(i,j) ∈ region l)
    {t : Site} (hx : -r ≤ t.1 ∧ t.1 ≤ r) (hy : -r ≤ t.2 ∧ t.2 ≤ r) :
    z+t ∈ region l := by
  have mid (j : ℤ) (hj : j ∈ ({-r,r} : Finset ℤ)) : z+(t.1,j) ∈ region l :=
    a.segment (h _ (by exact Finset.mem_insert_self ..) _ hj)
      (h r (by simp) _ hj) ⟨add_le_add_right hx.1 _,le_rfl⟩
      ⟨add_le_add_right hx.2 _,le_rfl⟩ (.inr rfl)
  exact a.segment (mid (-r) (by simp)) (mid r (by simp))
    ⟨le_rfl,add_le_add_right hy.1 _⟩ ⟨le_rfl,add_le_add_right hy.2 _⟩ (.inl rfl)

end Nearest

end Holsm
