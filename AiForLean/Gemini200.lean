import Mathlib
import Aesop
-- import Mathlib.Topology.Instances.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Lattice
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set
open Metric

/--
Command:
python afl/load_data.py lean.jsonl -n 200 -p main_prompt.md
--/

theorem problem_215042
  {α β : Type*} [MetricSpace α] [MetricSpace β]
  {A : Set α} {B : Set β}
  {U : Set α} {V : Set β} {W : Set (α × β)}
  (hU : ∃ U₀ : Set α, IsOpen U₀ ∧ U = U₀ ∩ A)
  (hV : ∃ V₀ : Set β, IsOpen V₀ ∧ V = V₀ ∩ B)
  (hW : ∃ W₀ : Set (α × β), IsOpen W₀ ∧ W = W₀ ∩ (A ×ˢ B)) :
  (∃ O₀ : Set (α × β), IsOpen O₀ ∧ (U ×ˢ V) = O₀ ∩ (A ×ˢ B)) ∧
  (∀ {p₁ : α} {p₂ : β},
      (p₁, p₂) ∈ W →
        ∃ ε₁ > (0 : ℝ), ∃ ε₂ > (0 : ℝ),
          (Metric.ball p₁ ε₁ ∩ A) ×ˢ (Metric.ball p₂ ε₂ ∩ B) ⊆ W) := by
  constructor
  · rcases hU with ⟨U₀, hU₀_open, hU_eq⟩
    rcases hV with ⟨V₀, hV₀_open, hV_eq⟩
    refine ⟨U₀ ×ˢ V₀, ?_, ?_⟩
    · rw [Metric.isOpen_iff] at hU₀_open hV₀_open ⊢
      intro p hp
      rw [Set.mem_prod] at hp
      rcases hp with ⟨hp₁, hp₂⟩
      obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := hU₀_open p.1 hp₁
      obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hV₀_open p.2 hp₂
      refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, ?_⟩
      intro q hq
      rw [Metric.mem_ball] at hq
      have hdist : max (dist q.1 p.1) (dist q.2 p.2) < min ε₁ ε₂ := by
        simpa [Prod.dist_eq] using hq
      have hq₁ : q.1 ∈ Metric.ball p.1 ε₁ := by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
      have hq₂ : q.2 ∈ Metric.ball p.2 ε₂ := by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Set.mem_prod]
      exact ⟨hε₁_sub hq₁, hε₂_sub hq₂⟩
    · ext x
      rw [hU_eq, hV_eq]
      simp only [Set.mem_prod, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxU₀, hxA⟩, ⟨hxV₀, hxB⟩⟩
        exact ⟨⟨hxU₀, hxV₀⟩, ⟨hxA, hxB⟩⟩
      · rintro ⟨⟨hxU₀, hxV₀⟩, ⟨hxA, hxB⟩⟩
        exact ⟨⟨hxU₀, hxA⟩, ⟨hxV₀, hxB⟩⟩
  · rcases hW with ⟨W₀, hW₀_open, hW_eq⟩
    intro p₁ p₂ hpW
    rw [hW_eq, Set.mem_inter_iff] at hpW
    rcases hpW with ⟨hpW₀, _⟩
    rw [Metric.isOpen_iff] at hW₀_open
    obtain ⟨ε, hε_pos, hε_sub⟩ := hW₀_open (p₁, p₂) hpW₀
    refine ⟨ε, hε_pos, ε, hε_pos, ?_⟩
    intro q hq
    rw [Set.mem_prod, Set.mem_inter_iff, Set.mem_inter_iff] at hq
    rcases hq with ⟨⟨hq₁_ball, hq₁_A⟩, ⟨hq₂_ball, hq₂_B⟩⟩
    rw [hW_eq, Set.mem_inter_iff]
    constructor
    · apply hε_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      rw [Metric.mem_ball] at hq₁_ball hq₂_ball
      exact max_lt hq₁_ball hq₂_ball
    · rw [Set.mem_prod]
      exact ⟨hq₁_A, hq₂_B⟩
