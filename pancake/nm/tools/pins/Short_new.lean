namespace Short
set_option autoImplicit false
unseal Nat.modCore Nat.div
theorem dcase {p : Prop} {m : Decidable p → Prop} (d : Decidable p) (neg : ∀ h : ¬ p, m (Decidable.intro Bool.false h))
    (pos : ∀ h : p, m (Decidable.intro Bool.true h)) : m d :=
  Decidable.rec (fun b => Bool.rec (motive := fun b => ∀ r : Bool.Reflects b p, m (Decidable.intro b r)) neg pos b) d

-- (only what every export has before Nat.div and Nat.mod may be used: no Eq.trans, no Bool.noConfusion)
theorem tr {a b c : Nat} (h1 : a = b) (h2 : b = c) : a = c := Eq.rec (motive := fun c _ => a = c) h1 h2

theorem modFuel (y : Nat) (hy : 0 < y) (f1 : Nat) : ∀ (x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
    Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2 :=
  Nat.rec (motive := fun f1 => ∀ (x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2)
    (fun x h1 _ _ => absurd h1 (Nat.not_succ_le_zero x))
    (fun f1 ih x h1 f2 => Nat.rec (motive := fun f2 => ∀ (h2 : x < f2),
        Nat.modCore.go y hy (Nat.succ f1) x h1 = Nat.modCore.go y hy f2 x h2)
      (fun h2 => absurd h2 (Nat.not_succ_le_zero x))
      (fun f2 _ h2 => dcase (m := fun d =>
          @dite Nat (y ≤ x) d (fun h => Nat.modCore.go y hy f1 (x - y) (Nat.div_rec_fuel_lemma hy h h1)) (fun _ => x)
          = @dite Nat (y ≤ x) d (fun h => Nat.modCore.go y hy f2 (x - y) (Nat.div_rec_fuel_lemma hy h h2)) (fun _ => x))
        (Nat.decLe y x) (fun _ => rfl)
        (fun h => ih (x - y) (Nat.div_rec_fuel_lemma hy h h1) f2 (Nat.div_rec_fuel_lemma hy h h2))) f2)
    f1

-- mod is the worker, for a positive divisor
theorem modGo (y : Nat) (hy : 0 < Nat.succ y) (z : Nat) :
    Nat.mod z (Nat.succ y) = Nat.modCore.go (Nat.succ y) hy (Nat.succ z) z (Nat.lt_succ_self z) :=
  Nat.rec (motive := fun z => Nat.mod z (Nat.succ y) = Nat.modCore.go (Nat.succ y) hy (Nat.succ z) z (Nat.lt_succ_self z))
    rfl
    (fun n _ => dcase (m := fun d =>
        @ite Nat (Nat.succ y ≤ Nat.succ n) d
          (@dite Nat (Nat.succ y ≤ Nat.succ n) d
            (fun h => Nat.modCore.go (Nat.succ y) hy (Nat.succ n) (Nat.succ n - Nat.succ y) (Nat.div_rec_fuel_lemma hy h (Nat.lt_succ_self (Nat.succ n))))
            (fun _ => Nat.succ n))
          (Nat.succ n)
        = @dite Nat (Nat.succ y ≤ Nat.succ n) d
            (fun h => Nat.modCore.go (Nat.succ y) hy (Nat.succ n) (Nat.succ n - Nat.succ y) (Nat.div_rec_fuel_lemma hy h (Nat.lt_succ_self (Nat.succ n))))
            (fun _ => Nat.succ n))
      (Nat.decLe (Nat.succ y) (Nat.succ n)) (fun _ => rfl) (fun _ => rfl))
    z

theorem modRec (x y : Nat) : Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.mod x y = Nat.mod (Nat.sub x y) y :=
  Nat.rec (motive := fun y => Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
      Nat.mod x y = Nat.mod (Nat.sub x y) y)
    -- (y = 0: x mod 0 and (x - 0) mod 0 are the same)
    (fun _ _ => rfl)
    (fun y _ hyx h1y => tr (modGo y (Nat.le_of_ble_eq_true h1y) x)
      (dcase (m := fun d => @dite Nat (Nat.succ y ≤ x) d
          (fun h => Nat.modCore.go (Nat.succ y) (Nat.le_of_ble_eq_true h1y) x (x - Nat.succ y) (Nat.div_rec_fuel_lemma (Nat.le_of_ble_eq_true h1y) h (Nat.lt_succ_self x)))
          (fun _ => x) = Nat.mod (Nat.sub x (Nat.succ y)) (Nat.succ y))
        (Nat.decLe (Nat.succ y) x)
        (fun h => absurd (Nat.le_of_ble_eq_true hyx) h)
        (fun h => tr
          (modFuel (Nat.succ y) (Nat.le_of_ble_eq_true h1y) x (x - Nat.succ y) (Nat.div_rec_fuel_lemma (Nat.le_of_ble_eq_true h1y) h (Nat.lt_succ_self x))
            (Nat.succ (x - Nat.succ y)) (Nat.lt_succ_self (x - Nat.succ y)))
          (Eq.symm (modGo y (Nat.le_of_ble_eq_true h1y) (Nat.sub x (Nat.succ y)))))))
    y

theorem divFuel (y : Nat) (hy : 0 < y) (f1 : Nat) : ∀ (x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
    Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2 :=
  Nat.rec (motive := fun f1 => ∀ (x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
      Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2)
    (fun x h1 _ _ => absurd h1 (Nat.not_succ_le_zero x))
    (fun f1 ih x h1 f2 => Nat.rec (motive := fun f2 => ∀ (h2 : x < f2),
        Nat.div.go y hy (Nat.succ f1) x h1 = Nat.div.go y hy f2 x h2)
      (fun h2 => absurd h2 (Nat.not_succ_le_zero x))
      (fun f2 _ h2 => dcase (m := fun d =>
          @dite Nat (y ≤ x) d (fun h => Nat.succ (Nat.div.go y hy f1 (x - y) (Nat.div_rec_fuel_lemma hy h h1))) (fun _ => Nat.zero)
          = @dite Nat (y ≤ x) d (fun h => Nat.succ (Nat.div.go y hy f2 (x - y) (Nat.div_rec_fuel_lemma hy h h2))) (fun _ => Nat.zero))
        (Nat.decLe y x) (fun _ => rfl)
        (fun h => congrArg Nat.succ (ih (x - y) (Nat.div_rec_fuel_lemma hy h h1) f2 (Nat.div_rec_fuel_lemma hy h h2)))) f2)
    f1

theorem divRec (x y : Nat) : Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.div x y = Nat.succ (Nat.div (Nat.sub x y) y) :=
  Nat.rec (motive := fun y => Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
      Nat.div x y = Nat.succ (Nat.div (Nat.sub x y) y))
    (fun _ h => Eq.rec (motive := fun b _ => Nat.div x Nat.zero = Bool.rec (motive := fun _ => Nat)
      (Nat.div x Nat.zero) (Nat.succ (Nat.div (Nat.sub x Nat.zero) Nat.zero)) b) rfl h)
    (fun y _ hyx h1y =>
      dcase (m := fun d => @dite Nat (Nat.succ y ≤ x) d
          (fun h => Nat.succ (Nat.div.go (Nat.succ y) (Nat.le_of_ble_eq_true h1y) x (x - Nat.succ y) (Nat.div_rec_fuel_lemma (Nat.le_of_ble_eq_true h1y) h (Nat.lt_succ_self x))))
          (fun _ => Nat.zero) = Nat.succ (Nat.div (Nat.sub x (Nat.succ y)) (Nat.succ y)))
        (Nat.decLe (Nat.succ y) x)
        (fun h => absurd (Nat.le_of_ble_eq_true hyx) h)
        (fun h => congrArg Nat.succ
          (divFuel (Nat.succ y) (Nat.le_of_ble_eq_true h1y) x (x - Nat.succ y) (Nat.div_rec_fuel_lemma (Nat.le_of_ble_eq_true h1y) h (Nat.lt_succ_self x))
            (Nat.succ (x - Nat.succ y)) (Nat.lt_succ_self (x - Nat.succ y)))))
    y

theorem modRecCert : ∀ (x y : Nat), Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.mod x y = Nat.mod (Nat.sub x y) y := modRec
theorem divRecCert : ∀ (x y : Nat), Nat.ble y x = Bool.true → Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.div x y = Nat.succ (Nat.div (Nat.sub x y) y) := divRec
end Short
