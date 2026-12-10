import Mathlib

open SimpleGraph

def ugurluSurvivors {V : Type*} [DecidableEq V] (D : Finset V) : Set V :=
  {v | v ∉ D}

def ugurluSurvivorGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (D : Finset V) :
    SimpleGraph (ugurluSurvivors D) :=
  G.induce (ugurluSurvivors D)

private instance ugurluFintypeSurvivors {V : Type*} [DecidableEq V] [Fintype V]
    (D : Finset V) : Fintype (ugurluSurvivors D) :=
  Fintype.ofFinset (Dᶜ) (by simp [ugurluSurvivors])

private instance ugurluDecidableSurvivorAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) [DecidableRel G.Adj] :
    DecidableRel (ugurluSurvivorGraph G D).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))

def ugurluComponentSizes {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Multiset ℕ :=
  (Finset.univ : Finset (ugurluSurvivorGraph G D).ConnectedComponent).val.map
    (fun C => C.supp.toFinset.card)

def ugurluNC {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : ℕ :=
  (ugurluComponentSizes G D).card - 1

def ugurluPC {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : ℕ :=
  (Fintype.card V).choose 2 - ((ugurluComponentSizes G D).map (fun c => c.choose 2)).sum

def ugurluLCC {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : ℕ :=
  Fintype.card V - (ugurluComponentSizes G D).sup

def ugurluMaximum {V : Type*} [Fintype V] (score : Finset V → ℕ) (b : ℕ) : ℕ :=
  ((Finset.univ : Finset V).powersetCard b).sup score

def ugurluExactOptimizer {V : Type*} [Fintype V]
    (score : Finset V → ℕ) (b : ℕ) (D : Finset V) : Prop :=
  D.card = b ∧ score D = ugurluMaximum score b

noncomputable def ugurluRatio {V : Type*} [Fintype V]
    (target : Finset V → ℕ) (b : ℕ) (D : Finset V) : ℝ :=
  (target D : ℝ) / (ugurluMaximum target b : ℝ)

open scoped Classical

noncomputable def ugurluOptimisticRatio {V : Type*} [Fintype V]
    (source target : Finset V → ℕ) (b : ℕ) : ℝ :=
  let choices := ((Finset.univ : Finset V).powersetCard b).filter
    (fun D => source D = ugurluMaximum source b)
  (↑(choices.sup target : ℕ) : ℝ) / (ugurluMaximum target b : ℝ)

noncomputable def ugurluSubcubicRatios (b : ℕ) (pc : Bool) : Set ℝ :=
  {r | ∃ (V : Type) (f : Fintype V) (d : DecidableEq V)
      (G : SimpleGraph V) (a : DecidableRel G.Adj),
    letI := f
    letI := d
    letI := a
    let target := if pc then ugurluPC G else ugurluLCC G
    G.IsTree ∧ G.maxDegree ≤ 3 ∧ b < Fintype.card V ∧
      0 < ugurluMaximum target b ∧ r = ugurluOptimisticRatio (ugurluNC G) target b}

def wishpool_target_prop : Prop :=
  ∀ (b : ℕ), 2 ≤ b →
    (∀ ε : ℝ, 0 < ε →
      ∃ (V : Type) (f : Fintype V) (d : DecidableEq V)
          (G : SimpleGraph V) (a : DecidableRel G.Adj),
        letI := f
        letI := d
        letI := a
        G.IsTree ∧ b < Fintype.card V ∧
          0 < ugurluMaximum (ugurluNC G) b ∧
          0 < ugurluMaximum (ugurluPC G) b ∧
          0 < ugurluMaximum (ugurluLCC G) b ∧
          ∀ Dn Dp Dl : Finset V,
            ugurluExactOptimizer (ugurluNC G) b Dn →
            ugurluExactOptimizer (ugurluPC G) b Dp →
            ugurluExactOptimizer (ugurluLCC G) b Dl →
            ugurluRatio (ugurluNC G) b Dp < ε ∧ ugurluRatio (ugurluNC G) b Dl < ε ∧
            ugurluRatio (ugurluPC G) b Dn < ε ∧ ugurluRatio (ugurluLCC G) b Dn < ε) ∧
    (∀ {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (Δ : ℕ), G.Connected → b < Fintype.card V →
      3 ≤ Δ → G.maxDegree ≤ Δ → 0 < ugurluMaximum (ugurluNC G) b →
      (∀ D : Finset V, ugurluExactOptimizer (ugurluPC G) b D →
        1 / (↑(b * (Δ - 1)) : ℝ) ≤ ugurluRatio (ugurluNC G) b D) ∧
      (∀ D : Finset V, ugurluExactOptimizer (ugurluLCC G) b D →
        1 / (↑(b * (Δ - 1)) : ℝ) ≤ ugurluRatio (ugurluNC G) b D)) ∧
    (∀ pc : Bool, (ugurluSubcubicRatios b pc).Nonempty ∧ sInf (ugurluSubcubicRatios b pc) = 0) ∧
    (∀ {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → G.maxDegree ≤ 2 → b < Fintype.card V →
      (∃ D : Finset V, ugurluExactOptimizer (ugurluNC G) b D ∧
        ugurluExactOptimizer (ugurluPC G) b D ∧ ugurluExactOptimizer (ugurluLCC G) b D) ∧
      ∀ source target : Finset V → ℕ,
        (source = ugurluNC G ∨ source = ugurluPC G ∨ source = ugurluLCC G) →
        (target = ugurluNC G ∨ target = ugurluPC G ∨ target = ugurluLCC G) →
        0 < ugurluMaximum target b → ugurluOptimisticRatio source target b = 1)
