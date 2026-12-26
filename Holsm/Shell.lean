module

public import Holsm.Coupled

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

/-- Compactness upgrades the estimate on arbitrary converging sequences
of grid points to one cutoff for the entire momentum region. -/
lemma uniform_mesh (N : BulkNet) (q : Plane) (D : ℝ)
    (P : ∀ i, AddChar (N.src i).G ℂ → Plane → Prop)
    (h : ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop → ∀ (p : N.Modes) (u : ℕ → Plane)
      (x : Plane), Tendsto u (U : Filter ℕ) (𝓝 x) → ‖x-q‖ ≤ D →
      (∀ᶠ i in (U : Filter ℕ), matchesAt (N.src i).d (p i) (u i) ∧ ‖u i-q‖ ≤ D) →
      ∀ᶠ i in (U : Filter ℕ), P i (p i) (u i)) :
    ∀ᶠ i in atTop, ∀ p x, matchesAt (N.src i).d p x → ‖x-q‖ ≤ D → P i p x := by
  classical
  let B (i : ℕ) := ∀ p x, matchesAt (N.src i).d p x → ‖x-q‖ ≤ D → P i p x
  by_contra hn
  have hb : (atTop ⊓ 𝓟 {i | ¬B i}).NeBot :=
    frequently_iff_neBot.mp (show ∃ᶠ i in atTop, ¬B i from
      fun h' => hn (h'.mono fun _ hi => not_not.mp hi))
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {i | ¬B i})
  have ha : ∀ᶠ i in (U : Filter ℕ), ¬B i := le_principal_iff.mp (hU.trans inf_le_right)
  have he (i) : ∃ (p : AddChar (N.src i).G ℂ) (x : Plane),
      ¬B i → matchesAt (N.src i).d p x ∧ ‖x-q‖ ≤ D ∧ ¬P i p x := by
    by_cases hi : B i
    · exact ⟨0,0,fun hh => False.elim (hh hi)⟩
    unfold B at hi
    push Not at hi
    obtain ⟨p,x,hp,hx,hn⟩ := hi
    exact ⟨p,x,fun _ => ⟨hp,hx,hn⟩⟩
  choose p u hu using he
  have ht : ∀ᶠ i in (U : Filter ℕ), ‖u i‖ ≤ D+‖q‖ :=
    ha.mono fun i hi => (sub_le_iff_le_add.mp
      ((norm_sub_norm_le _ _).trans (hu i hi).2.1))
  have hv := ul_tend ht
  have hs := le_of_tendsto (hv.sub_const q).norm (ha.mono fun i hi => (hu i hi).2.1)
  have hP := h U (hU.trans inf_le_left) p u _ hv hs
    (ha.mono fun i hi => ⟨(hu i hi).1,(hu i hi).2.1⟩)
  obtain ⟨i,hi,hi'⟩ := (ha.and hP).exists
  exact (hu i hi).2.2 hi'

end BulkNet

open BulkNet

/-- Open-shell multiplicity: one slope works for all fixed positive energies, open
relative widths, and exponents. The volume threshold may depend on all
three. Multiplicity means the sector dimension, counting degeneracy. -/
theorem shell_count (N : BulkNet) (T : N.Actions) (k₀ : N.Modes) (h : N.Periodic T k₀) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (N.src i).G ℂ, (k - k₀ i) ∈ mesh (N.src i).d 0 (c*E) →
      vol (N.src i).G ^ b ≤
        (countAt (N.src i).K (T i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  obtain ⟨J,K,γ,c,ρ,a⟩ := N.common_scales
  obtain ⟨_,hl,hu,_⟩ := ratio_spec a.cal.one
  obtain ⟨w⟩ := Band.exists hl hu
  have hρ := a.cal.radius
  have hw := w.win.1.trans_le w.win.2.1
  refine ⟨coneWidth ρ w,by unfold coneWidth; positivity,?_⟩
  intro E he δ hδ b _
  obtain ⟨m,r,hr⟩ := tune a.cal.one w he hδ.1 b
  let P (i) (p : AddChar (N.src i).G ℂ) (_ : Plane) :=
    vol (N.src i).G ^ m < (countAt (N.src i).K (T i) (k₀ i+p) (shell E δ):ℝ)
  have hp := N.uniform_mesh 0 (coneWidth ρ w * E) P (by
    intro U hU p u x ht hx hpu
    rw [sub_zero] at hx
    exact selected h hU a he hδ.1 hr ⟨u,ht,hpu.mono fun i hi => hi.1⟩ hx)
  filter_upwards [hp] with i hi
  intro k hk
  obtain ⟨x,hx,hx'⟩ := mesh_iff.mp hk
  have ht := hi _ _ hx hx'
  unfold P at ht
  rw [add_sub_cancel] at ht
  exact le_trans ((Real.rpow_le_rpow_of_exponent_le (vol_one _) hr.gt).trans_eq
    (Real.rpow_natCast _ _)) ht.le

end Holsm
