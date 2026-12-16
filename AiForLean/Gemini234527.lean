import Mathlib
import Aesop
import Mathlib
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open MeasureTheory
open scoped BigOperators

namespace Problem
theorem problem_454586
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
  {X : Ω → EuclideanSpace ℝ (Fin n)}
  (hX_int : Integrable X μ)  (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ C) :
  (∫ ω, X ω ∂μ) ∈ C := by
  have key : ∀ (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {C : Set E}, Convex ℝ C →
      ∀ {X : Ω → E}, Integrable X μ → (∀ᵐ ω ∂μ, X ω ∈ C) →
      (∫ ω, X ω ∂μ) ∈ C := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro E _ _ _ hd C hC X hX_int hX_mem
      haveI : (ae μ).NeBot := Measure.ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
      obtain ⟨ω₀, hω₀⟩ := hX_mem.exists
      by_cases hd0 : d = 0
      · subst hd0
        haveI : Subsingleton E := not_nontrivial_iff_subsingleton.mp fun h => by
          have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff.mpr h
          omega
        rwa [Subsingleton.elim (∫ ω, X ω ∂μ) (X ω₀)]
      · set m : E := ∫ ω, X ω ∂μ with hm_def
        by_contra hmC
        let a₀ : E := X ω₀
        have ha₀ : a₀ ∈ C := hω₀
        let C₀ : Set E := {y | y + a₀ ∈ C}
        have h0_mem : (0 : E) ∈ C₀ := by simp [C₀, ha₀]
        have hC₀ : Convex ℝ C₀ := by
          intro x hx y hy a b ha hb hab
          show a • x + b • y + a₀ ∈ C
          have heq : a • x + b • y + a₀ = a • (x + a₀) + b • (y + a₀) := by
            rw [smul_add, smul_add]
            have h1 : a • a₀ + b • a₀ = a₀ := by rw [← add_smul, hab, one_smul]
            rw [← h1]
            abel
          rw [heq]
          exact hC hx hy ha hb hab
        let S : Submodule ℝ E := Submodule.span ℝ C₀
        have ⟨f, hf_ne, hf_le⟩ : ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ x ∈ C, f x ≤ f m := by
          by_cases hspan : S = ⊤
          · have hfg : (⊤ : Submodule ℝ E).FG := Module.Finite.fg_top
            obtain ⟨g, hg⟩ := hfg
            have hfin : ∀ x : E, ∃ s : Finset E, (s : Set E) ⊆ C₀ ∧
                x ∈ Submodule.span ℝ (s : Set E) := by
              intro x
              have hx : x ∈ Submodule.span ℝ C₀ := hspan ▸ Submodule.mem_top
              rw [Submodule.mem_span_set] at hx
              rcases hx with ⟨c, hc_supp, rfl⟩
              refine ⟨c.support, hc_supp, ?_⟩
              rw [Finsupp.sum]
              exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span hi)
            choose s hs_sub hs_mem using hfin
            let S₀ : Finset E := g.biUnion s
            have hS₀_sub : (S₀ : Set E) ⊆ C₀ := by
              intro y hy
              rw [Finset.mem_coe, Finset.mem_biUnion] at hy
              rcases hy with ⟨x, _, hyx⟩
              exact hs_sub x hyx
            have hS₀_span : Submodule.span ℝ (S₀ : Set E) = ⊤ := by
              rw [eq_top_iff, ← hg, Submodule.span_le]
              intro x hx
              have hxS : s x ⊆ S₀ := Finset.subset_biUnion_of_mem s hx
              exact Submodule.span_mono (Finset.coe_subset.mpr hxS) (hs_mem x)
            obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (S₀ : Set E)
            have ht_span_top : Submodule.span ℝ t = ⊤ := ht_span.trans hS₀_span
            have ht_fin : t.Finite := S₀.finite_toSet.subset ht_sub
            letI : Fintype t := ht_fin.fintype
            let L_map : (t → ℝ) →ₗ[ℝ] E :=
              { toFun := fun c => ∑ i : t, c i • (i : E)
                map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
                map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
            have hL_inj : Function.Injective L_map := by
              intro c₁ c₂ h
              have h0 : L_map (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
              have h1 : ∀ i : t, (c₁ - c₂) i = 0 :=
                Fintype.linearIndependent_iff.mp ht_li (c₁ - c₂) h0
              ext i
              exact sub_eq_zero.mp (h1 i)
            have hL_surj : Function.Surjective L_map := by
              intro x
              have hx : x ∈ Submodule.span ℝ t := ht_span_top ▸ Submodule.mem_top
              rw [Submodule.mem_span_set] at hx
              rcases hx with ⟨c, hc_supp, rfl⟩
              refine ⟨fun i : t => c i, ?_⟩
              show ∑ i : t, c i • (i : E) = c.sum (fun i a => a • i)
              rw [Finsupp.sum]
              rw [← Finset.sum_subset (s₁ := c.support) (s₂ := ht_fin.toFinset)
                (fun a ha => ht_fin.mem_toFinset.mpr (hc_supp ha))
                (fun a _ ha => by
                  have hca : c a = 0 := by simpa using ha
                  simp [hca])]
              refine Finset.sum_nbij (fun i : t => (i : E)) ?_ ?_ ?_ ?_
              · intro i _; exact ht_fin.mem_toFinset.mpr i.2
              · intro i _ j _ h; exact Subtype.ext h
              · intro a ha; exact ⟨⟨a, ht_fin.mem_toFinset.mp ha⟩, Finset.mem_univ _, rfl⟩
              · intro i _; rfl
            let e : (t → ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofBijective L_map ⟨hL_inj, hL_surj⟩
            let U : Set (t → ℝ) := {c | (∀ i : t, 0 < c i) ∧ ∑ i : t, c i < 1}
            have hU_open : IsOpen U := by
              have h1 : IsOpen {c : t → ℝ | ∀ i : t, 0 < c i} := by
                have heq : {c : t → ℝ | ∀ i : t, 0 < c i} = ⋂ i : t, {c : t → ℝ | 0 < c i} := by
                  ext c; simp
                rw [heq]
                exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
              have h2 : IsOpen {c : t → ℝ | ∑ i : t, c i < 1} :=
                isOpen_lt (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
              exact h1.inter h2
            let V : Set E := e.symm ⁻¹' U
            have hV_open : IsOpen V :=
              hU_open.preimage (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap)
            have hV_nonempty : V.Nonempty := by
              let c₀ : t → ℝ := fun _ => 1 / (Fintype.card t + 1 : ℝ)
              have hc₀_U : c₀ ∈ U := by
                refine ⟨fun _ => by positivity, ?_⟩
                simp only [c₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hpos : (0 : ℝ) < Fintype.card t + 1 := by positivity
                rw [mul_one_div, div_lt_one hpos]
                linarith
              exact ⟨e c₀, by simpa [V] using hc₀_U⟩
            have hV_sub : V ⊆ C₀ := by
              intro x hx
              set c : t → ℝ := e.symm x
              have hc_pos : ∀ i : t, 0 < c i := hx.1
              have hc_sum : ∑ i : t, c i < 1 := hx.2
              let w : Option t → ℝ := fun
                | none => 1 - ∑ i : t, c i
                | some i => c i
              let p : Option t → E := fun
                | none => 0
                | some i => (i : E)
              have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Option t)), 0 ≤ w j := by
                intro j _
                cases j with
                | none => dsimp [w]; linarith
                | some i => exact (hc_pos i).le
              have hw_sum : ∑ j ∈ (Finset.univ : Finset (Option t)), w j = 1 := by
                rw [Fintype.sum_option]
                dsimp [w]
                ring
              have hp_mem : ∀ j ∈ (Finset.univ : Finset (Option t)), p j ∈ C₀ := by
                intro j _
                cases j with
                | none => exact h0_mem
                | some i => exact hS₀_sub (ht_sub i.2)
              have hcomb : ∑ j ∈ (Finset.univ : Finset (Option t)), w j • p j ∈ C₀ :=
                hC₀.sum_mem hw_nonneg hw_sum hp_mem
              have hx_eq : ∑ j ∈ (Finset.univ : Finset (Option t)), w j • p j = x := by
                rw [Fintype.sum_option]
                dsimp [w, p]
                rw [smul_zero, zero_add]
                exact e.apply_symm_apply x
              rwa [hx_eq] at hcomb
            obtain ⟨x₀, hx₀⟩ := hV_nonempty
            let a₁ : E := x₀ + a₀
            have ha₁ : a₁ ∈ interior C := by
              let W : Set E := (fun y => y - a₀) ⁻¹' V
              have hW_open : IsOpen W := hV_open.preimage (continuous_id.sub continuous_const)
              have hW_sub : W ⊆ C := by
                intro y hy
                have hmem : y - a₀ ∈ C₀ := hV_sub hy
                show y ∈ C
                have : (y - a₀) + a₀ ∈ C := hmem
                simpa using this
              have ha₁_W : a₁ ∈ W := by
                show (x₀ + a₀) - a₀ ∈ V
                simpa using hx₀
              exact mem_interior.mpr ⟨W, hW_sub, hW_open, ha₁_W⟩
            have hm_int : m ∉ interior C := fun h => hmC (interior_subset h)
            obtain ⟨f, hf_int⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hm_int
            have hf_ne : f ≠ 0 := by
              intro h0
              have := hf_int a₁ ha₁
              rw [h0] at this
              simp at this
            have hf_le : ∀ x ∈ C, f x ≤ f m := by
              intro x hx
              by_contra hlt
              push_neg at hlt
              have ha₁_lt : f a₁ < f m := hf_int a₁ ha₁
              set τ : ℝ := (f x - f m) / (2 * (f x - f a₁))
              have hτ_pos : 0 < τ := div_pos (by linarith) (by linarith)
              have hτ_lt : τ < 1 := by
                rw [div_lt_one (by linarith)]
                linarith
              have hyt_int : τ • a₁ + (1 - τ) • x ∈ interior C := by
                rcases mem_interior.mp ha₁ with ⟨U', hU'_sub, hU'_open, ha₁_U'⟩
                let W' : Set E := (fun v => τ⁻¹ • (v - (1 - τ) • x)) ⁻¹' U'
                have hW'_open : IsOpen W' :=
                  hU'_open.preimage (continuous_const.smul (continuous_id.sub continuous_const))
                have hW'_sub