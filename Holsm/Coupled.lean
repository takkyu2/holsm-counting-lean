module

public import Holsm.Tuning

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {J K γ c ρ E δ b ε d : ℝ} {w : Band ε} {m n : ℕ}
variable {T₀ : N.Actions} {k u t : N.Modes}

lemma coupled (per : N.Periodic T₀ k) (hU : (U : Filter ℕ) ≤ atTop)
    (he : 0 < E) (hδ : 0 < δ)
    (h : Tuning J w E δ b r m) (s : Screen N r w d)
    (hp : N.ToPoint U p x) (hq : N.ToPoint U q y)
    (hu : N.ToPoint U u (((m:ℝ)+1)⁻¹ • x - y)) (ht : N.ToPoint U t (-y))
    (hm : ∃ c > 0, ∀ᶠ i in (U : Filter ℕ), c ≤ ‖s.joint q u t i (N.omega i)‖^2) :
    ∀ᶠ i in (U : Filter ℕ), vol (N.src i).G ^ m <
      (countAt (N.src i).K (T₀ i) (k i + p i) (shell E δ):ℝ) := by
  let τ := min 1 (s.tol/2)
  have hτ : 0 < τ := lt_min zero_lt_one (half_pos s.tol_pos)
  have hτ' : τ ≤ 1 := min_le_left _ _
  have hτ₁ : 2*τ ≤ s.tol := by linarith [show τ ≤ s.tol/2 from min_le_right _ _]
  have hτ₂ : τ ≤ s.tol := by linarith
  let M := (1+δ)*E
  have hM : E ≤ M := by unfold M; nlinarith
  have ha := w.win.1
  have hr := h.unit.1
  have hd := s.hd
  have hrate : 0 < d/4 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (E/(2*(w.a*r)))
  have hn' := (div_lt_iff₀ (by positivity : 0 < 2*(w.a*r))).mp hn
  obtain ⟨l,hl⟩ := exists_nat_gt ((M+w.b*r)/(w.a*r))
  have hl' := (div_lt_iff₀ (by positivity : 0 < w.a*r)).mp hl
  let R := rungCost N.J r w l
  have hR : 0 < R := rung_pos (N.valid 0) hr w l
  obtain ⟨D,hD⟩ := get_budget hR.le hrate
  let a (i : ℕ) := 2*(D^(n+(m+1))*((d/4+R)*s.margin i +
      (N.J/τ^2)^(m+1)/vol (N.src i).G)) + 2*(energy (N.src i).K (N.omega i)/(E/2))
  have hs : Tendsto a atTop (𝓝 0) := by
    have hz : Tendsto (fun i => (N.J/τ^2)^(m+1)/vol (N.src i).G) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop N.volume_large
    simpa only [a,omega,mul_zero,add_zero,zero_div] using
      ((((s.margin_zero.const_mul (d/4+R)).add hz).const_mul (D^(n+(m+1)))).const_mul 2).add
        ((N.cold.div_const (E/2)).const_mul 2)
  obtain ⟨c,hc,hm⟩ := hm
  filter_upwards [hm, (hs.mono_left hU).eventually (gt_mem_nhds hc),
    (N.grid_rate.mono_left hU).eventually (ge_mem_nhds hτ), increments hU hp m hτ,
    hq.mem s.tol_pos, hu.mem s.tol_pos, ht.mem s.tol_pos] with i hi hi' hg hinc h₁ h₂ h₃
  obtain ⟨z,hz,hz'⟩ := hinc
  by_contra! hx
  have hv := N.valid i
  have hp' := per i
  have hh := ladder_exists hp' hv h.unit w hl'
  have h0 : (countAt (N.src i).K (T₀ i) (k i+∑ j ∈ Finset.range (m+1), z j)
      (Ioo ((1-δ)*E) M) : ℝ) ≤ vol (N.src i).G^m := by rw [hz]; exact hx
  have hy := s.joint_bound q u t i
  have ht' := sparse_window hh hv.pos hp'.inv hy hrate (s.nonneg i) (hD _ (s.nonneg i))
    hp'.ref hv.unit.le hv.micro.grid hg hτ' z hz'
    (fun j hj => s.boost q u t q (.inl rfl) i j h₁ (mesh_mono hj hτ₂))
    (fun j hj => s.boost q u t u (.inr (.inl rfl)) i j h₂ (mesh_mono hj hτ₁))
    (fun j hj => s.boost q u t t (.inr (.inr rfl)) i j h₃ (mesh_mono hj hτ₂))
    (half_pos he) (by nlinarith) h.thin (h.start he) hn' h0
  exact not_lt.mpr (hi.trans ht') hi'

lemma selected (per : N.Periodic T₀ k) (hU : (U : Filter ℕ) ≤ atTop)
    (a : N.Scales J K γ c ρ) {w : Band (loss J)}
    (he : 0 < E) (hδ : 0 < δ) (h : Tuning J w E δ b r m)
    (hp : N.ToPoint U p x) (hx : ‖x‖ ≤ coneWidth ρ w * E) :
    ∀ᶠ i in (U : Filter ℕ), vol (N.src i).G ^ m <
      (countAt (N.src i).K (T₀ i) (k i + p i) (shell E δ):ℝ) := by
  let y := center γ r
  let z := ((m:ℝ)+1)⁻¹ • x
  obtain ⟨q,hq⟩ := N.mode_exists hU y
  obtain ⟨u,hu⟩ := N.mode_exists hU (z-y)
  have hc := a.cal.cpos
  have hr := h.unit.1
  have ht : 0 < threshold c r := by unfold threshold; positivity
  obtain ⟨s⟩ := Screen.exists N h.unit w ht
  have hρ := (mul_pos a.cal.radius hr).le
  have h₁ : nearby γ r ρ y := Or.inl (by simpa [y] using hρ)
  have h₂ : nearby γ r ρ (z-y) := Or.inr (by
    rw [show z-y- -center γ r = z by unfold y; abel]
    exact h.shift hx)
  have h₃ : nearby γ r ρ (-y) := Or.inr (by simpa [y] using hρ)
  exact coupled per hU he hδ h s hp hq hu hq.neg
    (s.mass a hU h.small hq hu hq.neg h₁ h₂ h₃)

end BulkNet

end Holsm
