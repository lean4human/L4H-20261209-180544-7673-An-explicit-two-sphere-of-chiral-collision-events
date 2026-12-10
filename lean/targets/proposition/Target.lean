import Mathlib

open Matrix

-- Source §1: Minkowski product x·y = x⁰y⁰ - x¹y¹ - x²y² - x³y³.
def mdot (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

-- Minkowski metric diag(1,-1,-1,-1).
def eta : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

-- SO⁺(1,3): Lorentz matrices (Λᵀ η Λ = η) with det 1 and Λ⁰₀ > 0 (orthochronous).
def SOplus : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {Λ | Λᵀ * eta * Λ = eta ∧ Λ.det = 1 ∧ 0 < Λ 0 0}

-- Source §1: parity 𝒫x = (x⁰,-x¹,-x²,-x³).
def parity (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then x μ else -x μ

def parityEv {m : ℕ} (e : Fin m → Fin 4 → ℝ) : Fin m → Fin 4 → ℝ :=
  fun i => parity (e i)

-- Action of (Λ, σ): a common Lorentz transformation and a relabelling of slots.
def act {m : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin m))
    (e : Fin m → Fin 4 → ℝ) : Fin m → Fin 4 → ℝ :=
  fun i => Λ *ᵥ e (σ i)

-- Source §1: e is chiral if g e ≠ 𝒫 e for every g in SO⁺(1,3) × (allowed permutations).
def chiralWrt {m : ℕ} (H : Set (Equiv.Perm (Fin m))) (e : Fin m → Fin 4 → ℝ) : Prop :=
  ∀ Λ ∈ SOplus, ∀ σ ∈ H, act Λ σ e ≠ parityEv e

-- S₂(pq) × S₂(ab): permutations of the slots (p,q,a,b) = (0,1,2,3) preserving {p,q}.
def pairPerms : Set (Equiv.Perm (Fin 4)) :=
  {σ | ∀ i : Fin 4, ((σ i : ℕ) < 2 ↔ (i : ℕ) < 2)}

-- Source (eq:family): p=(30,0,0,1), q=(20,0,0,-1), a_v=(10+s,A,0,d), b_v=(10-s,0,B,-d),
-- A = √(4+t), B = √(4-t).
noncomputable def family (s t d : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![30, 0, 0, 1],
    ![20, 0, 0, -1],
    ![10 + s, Real.sqrt (4 + t), 0, d],
    ![10 - s, 0, Real.sqrt (4 - t), -d]]

def wishpool_target_prop : Prop :=
  ∀ s t d : ℝ, s ^ 2 + t ^ 2 + d ^ 2 = 1 → chiralWrt pairPerms (family s t d)
