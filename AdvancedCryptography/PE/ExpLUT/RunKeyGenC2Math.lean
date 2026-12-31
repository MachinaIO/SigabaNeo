import PE.ExpLUT.RunKeyGenC2Loop

/-!
# The key and the output of `keyMidC2`, over abstract dimensions

* `hasR_gk_zero`, `hasR_gk_last`: the key buffer before and after the loop;
* `words_eq`: the two unpacked words are the secret key word.

The statements are over abstract dimensions `D`, so that ring elements of `Rg D` and of
`RR D.N D.K` are compared without evaluating concrete dimensions.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

section Generic

variable (D : Dims)

theorem hasR_gk_zero {k1 k0 : Keyt D} {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (keyF D k0)) : HasR D.N D.K s b n (Gk D k1 k0 0) :=
  hasR_congr h fun r _ => (gk_zero D k1 k0 r).symm

theorem hasR_gk_last (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Keyt D) {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (Gk D (kOf D T z p) p (2 ^ D.b))) :
    HasR D.N D.K s b n (keyF D (kOf D T z p)) :=
  hasR_congr h fun r _ => gk_last D T z p r

theorem unchunk_app (w : ℕ) (a b : List ℕ) : unchunk w (a ++ b) = unchunk w a ++ unchunk w b :=
  List.flatMap_append

/-- **The two unpacked words** are the secret key word. -/
theorem words_eq {κ : ℕ} (m : MPKt D κ) (k : Keyt D) :
    unchunk D.K (rlist D.N D.K (nMPK D κ) (mpkF D m)) ++
        unchunk D.K (rlist D.N D.K (nKey D) (keyF D k)) = skWord D m k := by
  rw [skWord, ringsWord, List.flatMap_append, unchunk_app, mpkF, keyF,
    rlist_lget D _ (length_mpkList m), rlist_lget D _ (length_keyList k)]

theorem bitsToNats_append (a b : List Bool) : bitsToNats a ++ bitsToNats b = bitsToNats (a ++ b) :=
  (List.map_append ..).symm

end Generic

/-- Two writes filling an array. -/
theorem wr_two (a : Array ℕ) (Y1 Y2 : List ℕ) (h : a.size = Y1.length + Y2.length) :
    wr (wr a 0 Y1) Y1.length Y2 = (Y1 ++ Y2).toArray := by
  have e1 : wr a 0 Y1 = (Y1 ++ a.toList.drop Y1.length ++ []).toArray := by
    simp [wr]
  rw [e1, wr_mid _ _ _ _ _ rfl (by simp [h]), List.append_nil]

end AdvancedCryptography.ExpLUT.Arch.KGC2
