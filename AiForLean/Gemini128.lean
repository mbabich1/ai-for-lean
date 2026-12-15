import Mathlib
import Aesop
import Mathlib.Topology.Basic
-- import Mathlib.Topology.Separation
import Mathlib.Data.Set.Lattice
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat
open Set

-- Note: With the placeholder definitions `IsCompactSet := True` and
-- `IsConnectedSet := True`, the theorem is false (counterexample: X = ℕ with
-- the discrete topology and A n = {m | n ≤ m}). We use the standard Mathlib
-- topological definitions so that the theorem accurately formalizes the problem.
def IsCompactSet {α : Type*} [TopologicalSpace α] (s : Set α) : Prop := IsCompact s
def IsConnectedSet {α : Type*} [TopologicalSpace α] (s : Set α) : Prop := IsConnected s

private lemma isOpen_finset_biInter {X ι : Type*} [TopologicalSpace X]
    (t : Finset ι) (u : ι → Set X) (hu : ∀ i ∈ t, IsOpen (u i)) :
    IsOpen (⋂ i ∈ t, u i) := by
  induction t using Finset.induction_on with
  | empty =>
    have h : (⋂ i ∈ (∅ : Finset ι), u i) = univ := by ext x; simp
    rw [h]
    exact isOpen_univ
  | insert a s _ ih =>
    have h : (⋂ i ∈ insert a s, u i) = u a ∩ (⋂ i ∈ s, u i) := by
      ext x
      simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
      constructor
      · intro hx
        exact ⟨hx a (Or.inl rfl), fun i hi => hx i (Or.inr hi)⟩
      · rintro ⟨hxa, hxs⟩ i (rfl | hi)
        · exact hxa
        · exact hxs i hi
    rw [h]
    exact (hu a (Finset.mem_insert_self a s)).inter
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))

private lemma compact_iInter_nonempty {X : Type*} [TopologicalSpace X] [T2Space X]
    {B : ℕ → Set X}
    (h_nonempty : ∀ n, (B n).Nonempty)
    (h_compact : ∀ n, IsCompact (B n))
    (h_decr : ∀ n, B (n + 1) ⊆ B n) :
    (⋂ n, B n).Nonempty := by
  have h_anti : ∀ {m n : ℕ}, m ≤ n → B n ⊆ B m := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (h_decr _).trans ih
  have h_closed : ∀ n, IsClosed (B n) := fun n => (h_compact n).isClosed
  by_contra h_empty
  have h_cover : B 0 ⊆ ⋃ n, (B n)ᶜ := by
    intro x _
    by_contra hx
    apply h_empty
    refine ⟨x, mem_iInter.mpr fun n => ?_⟩
    by_contra hxn
    exact hx (mem_iUnion.mpr ⟨n, hxn⟩)
  obtain ⟨t, ht⟩ := (h_compact 0).elim_finite_subcover (fun n => (B n)ᶜ)
    (fun n => (h_closed n).isOpen_compl) h_cover
  have h_bound : ∃ N : ℕ, ∀ n ∈ t, n ≤ N := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      rcases ih with ⟨M, hM⟩
      refine ⟨max a M, fun n hn => ?_⟩
      rcases Finset.mem_insert.mp hn with rfl | hns
      · exact le_max_left a M
      · exact (hM n hns).trans (le_max_right a M)
  rcases h_bound with ⟨N, hN⟩
  rcases h_nonempty N with ⟨x, hxN⟩
  have hx0 : x ∈ B 0 := h_anti (Nat.zero_le N) hxN
  have hxt : x ∈ ⋃ n ∈ t, (B n)ᶜ := ht hx0
  simp only [mem_iUnion, mem_compl_iff] at hxt
  rcases hxt with ⟨n, hnt, hxn⟩
  exact hxn (h_anti (hN n hnt) hxN)

private lemma separate_point_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {x : X} {K : Set X} (hK : IsCompact K) (hx : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ Disjoint U V := by
  have hsep : ∀ y : K, ∃ u v : Set X,
      IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y.1 ∈ v ∧ Disjoint u v := by
    intro y
    have hne : x ≠ y.1 := fun h => hx (h ▸ y.2)
    exact t2_separation hne
  let u : K → Set X := fun y => Classical.choose (hsep y)
  let v : K → Set X := fun y => Classical.choose (Classical.choose_spec (hsep y))
  have huv : ∀ y : K,
      IsOpen (u y) ∧ IsOpen (v y) ∧ x ∈ u y ∧ y.1 ∈ v y ∧ Disjoint (u y) (v y) :=
    fun y => Classical.choose_spec (Classical.choose_spec (hsep y))
  have h_cover : K ⊆ ⋃ y : K, v y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, (huv ⟨y, hy⟩).2.2.2.1⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover v (fun y => (huv y).2.1) h_cover
  refine ⟨⋂ y ∈ t, u y, ⋃ y ∈ t, v y, ?_, ?_, ?_, ht, ?_⟩
  · exact isOpen_finset_biInter t u (fun y _ => (huv y).1)
  · exact isOpen_iUnion fun y => isOpen_iUnion fun _ => (huv y).2.1
  · simp only [mem_iInter]
    intro y _
    exact (huv y).2.2.1
  · rw [Set.disjoint_left]
    intro z hzU hzV
    simp only [mem_iUnion] at hzV
    rcases hzV with ⟨y, hyt, hzv⟩
    simp only [mem_iInter] at hzU
    have hzu : z ∈ u y := hzU y hyt
    exact Set.disjoint_left.mp (huv y).2.2.2.2 hzu hzv

private lemma separate_compact_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K₁ ⊆ U ∧ K₂ ⊆ V ∧ Disjoint U V := by
  have hsep : ∀ x : K₁, ∃ u v : Set X,
      IsOpen u ∧ IsOpen v ∧ x.1 ∈ u ∧ K₂ ⊆ v ∧ Disjoint u v := by
    intro x
    have hx : x.1 ∉ K₂ := Set.disjoint_left.mp hdisj x.2
    exact separate_point_compact hK₂ hx
  let u : K₁ → Set X := fun x => Classical.choose (hsep x)
  let v : K₁ → Set X := fun x => Classical.choose (Classical.choose_spec (hsep x))
  have huv : ∀ x : K₁,
      IsOpen (u x) ∧ IsOpen (v x) ∧ x.1 ∈ u x ∧ K₂ ⊆ v x ∧ Disjoint (u x) (v x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hsep x))
  have h_cover : K₁ ⊆ ⋃ x : K₁, u x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (huv ⟨x, hx⟩).2.2.1⟩
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover u (fun x => (huv x).1) h_cover
  refine ⟨⋃ x ∈ t, u x, ⋂ x ∈ t, v x, ?_, ?_, ht, ?_, ?_⟩
  · exact isOpen_iUnion fun x => isOpen_iUnion fun _ => (huv x).1
  · exact isOpen_finset_biInter t v (fun x _ => (huv x).2.1)
  · intro z hz
    simp only [mem_iInter]
    intro x _
    exact (huv x).2.2.2.1 hz
  · rw [Set.disjoint_left]
    intro z hzU hzV
    simp only [mem_iUnion] at hzU
    rcases hzU with ⟨x, hxt, hzu⟩
    simp only [mem_iInter] at hzV
    have hzv : z ∈ v x := hzV x hxt
    exact Set.disjoint_left.mp (huv x).2.2.2.2 hzu hzv

theorem problem_576028 {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : ℕ → Set X}
    (h_nonempty : ∀ n, (A n).Nonempty)
    (h_compact : ∀ n, IsCompactSet (A n))
    (h_connected : ∀ n, IsConnectedSet (A n))
    (h_decr : ∀ n, A (n + 1) ⊆ A n) :
    (⋂ n, A n).Nonempty ∧
      IsCompactSet (⋂ n, A n) ∧
      IsConnectedSet (⋂ n, A n) := by
  have hK_nonempty : (⋂ n, A n).Nonempty :=
    compact_iInter_nonempty h_nonempty h_compact h_decr
  have hA_closed : ∀ n, IsClosed (A n) := fun n => (h_compact n).isClosed
  have hK_closed : IsClosed (⋂ n, A n) := isClosed_iInter hA_closed
  have hK_compact : IsCompact (⋂ n, A n) :=
    (h_compact 0).of_isClosed_subset hK_closed (iInter_subset A 0)
  have hK_preconnected : IsPreconnected (⋂ n, A n) := by
    intro U V hU hV hKUV hKU hKV
    by_contra h_empty
    set K := ⋂ n, A n
    set K₁ := K ∩ U
    set K₂ := K ∩ V
    have hK₁_eq : K₁ = K ∩ Vᶜ := by
      ext x
      simp only [K₁, mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨hxK, hxU⟩
        refine ⟨hxK, fun hxV => h_empty ⟨x, hxK, hxU, hxV⟩⟩
      · rintro ⟨hxK, hxnV⟩
        refine ⟨hxK, ?_⟩
        rcases hKUV hxK with hxU | hxV
        · exact hxU
        · exact (hxnV hxV).elim
    have hK₂_eq : K₂ = K ∩ Uᶜ := by
      ext x
      simp only [K₂, mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨hxK, hxV⟩
        refine ⟨hxK, fun hxU => h_empty ⟨x, hxK, hxU, hxV⟩⟩
      · rintro ⟨hxK, hxnU⟩
        refine ⟨hxK, ?_⟩
        rcases hKUV hxK with hxU | hxV
        · exact (hxnU hxU).elim
        · exact hxV
    have hK₁_compact : IsCompact K₁ := by
      rw [hK₁_eq]
      exact hK_compact.of_isClosed_subset (hK_closed.inter hV.isClosed_compl) inter_subset_left
    have hK₂_compact : IsCompact K₂ := by
      rw [hK₂_eq]
      exact hK_compact.of_isClosed_subset (hK_closed.inter hU.isClosed_compl) inter_subset_left
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨hxK, hxU⟩ ⟨_, hxV⟩
      exact h_empty ⟨x, hxK, hxU, hxV⟩
    obtain ⟨U', V', hU'_open, hV'_open, hK₁U', hK₂V', hUV'_disj⟩ :=
      separate_compact_compact hK₁_compact hK₂_compact hK_disj
    have h_exists_N : ∃ N, A N ⊆ U' ∪ V' := by
      by_contra h_no_N
      push_neg at h_no_N
      let B : ℕ → Set X := fun n => A n ∩ (U' ∪ V')ᶜ
      have hB_nonempty : ∀ n, (B n).Nonempty := by
        intro n
        obtain ⟨x, hxAn, hxnot⟩ := Set.not_subset.mp (h_no_N n)
        exact ⟨x, hxAn, hxnot⟩
      have hB_compact : ∀ n, IsCompact (B n) := fun n =>
        (h_compact n).of_isClosed_subset
          ((hA_closed n).inter (hU'_open.union hV'_open).isClosed_compl)
          inter_subset_left
      have hB_decr : ∀ n, B (n + 1) ⊆ B n := fun n x hx =>
        ⟨h_decr n hx.1, hx.2⟩
      obtain ⟨x, hxB⟩ := compact_iInter_nonempty hB_nonempty hB_compact hB_decr
      have hxK : x ∈ K := mem_iInter.mpr fun n => (mem_iInter.mp hxB n).1
      have hxnot : x ∉ U' ∪ V' := (mem_iInter.mp hxB 0).2
      rcases hKUV hxK with hxU | hxV
      · exact hxnot (Or.inl (hK₁U' ⟨hxK, hxU⟩))
      · exact hxnot (Or.inr (hK₂V' ⟨hxK, hxV⟩))
    obtain ⟨N, hAN⟩ := h_exists_N
    have hAN_U' : (A N ∩ U').Nonempty := by
      rcases hKU with ⟨x, hxK, hxU⟩
      exact ⟨x, mem_iInter.mp hxK N, hK₁U' ⟨hxK, hxU⟩⟩
    have hAN_V' : (A N ∩ V').Nonempty := by
      rcases hKV with ⟨x, hxK, hxV⟩
      exact ⟨x, mem_iInter.mp hxK N, hK₂V' ⟨hxK, hxV⟩⟩
    obtain ⟨x, _, hxU', hxV'⟩ :=
      (h_connected N).2 U' V' hU'_open hV'_open hAN hAN_U' hAN_V'
    exact Set.disjoint_left.mp hUV'_disj hxU' hxV'
  exact ⟨hK_nonempty, hK_compact, ⟨hK_nonempty, hK_preconnected⟩⟩
