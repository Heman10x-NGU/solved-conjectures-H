module

public import Init
public import MathsConjectures.Problems.TemporalFairness3x8.Spec
public import MathsConjectures.Problems.TemporalFairness3x8.RupEngine
public import MathsConjectures.Problems.TemporalFairness3x8.Case0
public import MathsConjectures.Problems.TemporalFairness3x8.Case1
public import MathsConjectures.Problems.TemporalFairness3x8.Case2
public import MathsConjectures.Problems.TemporalFairness3x8.Case3
public import MathsConjectures.Problems.TemporalFairness3x8.Case4
public import MathsConjectures.Problems.TemporalFairness3x8.Case5
public import MathsConjectures.Problems.TemporalFairness3x8.Case6
public import MathsConjectures.Problems.TemporalFairness3x8.Case7
public import MathsConjectures.Problems.TemporalFairness3x8.Case8
public import MathsConjectures.Problems.TemporalFairness3x8.Case9

@[expose] public section

namespace Proof
open TF3x8

theorem resolution : Spec.Statement := by
  intro c
  apply symmetry_dispatch c
  intro k c' hord
  rcases k with ⟨kv, hkv⟩
  match kv, hkv, hord with
  | 0, _, hord => exact TF3x8.Case0.solve c' hord
  | 1, _, hord => exact TF3x8.Case1.solve c' hord
  | 2, _, hord => exact TF3x8.Case2.solve c' hord
  | 3, _, hord => exact TF3x8.Case3.solve c' hord
  | 4, _, hord => exact TF3x8.Case4.solve c' hord
  | 5, _, hord => exact TF3x8.Case5.solve c' hord
  | 6, _, hord => exact TF3x8.Case6.solve c' hord
  | 7, _, hord => exact TF3x8.Case7.solve c' hord
  | 8, _, hord => exact TF3x8.Case8.solve c' hord
  | 9, _, hord => exact TF3x8.Case9.solve c' hord
  | n + 10, hkv, _ => omega

end Proof
