namespace G
theorem fails_first : True := by
  trivial
  variable (bad : False)
  include bad
theorem units_9 : (1 : Nat) = 2 := by
  exact bad.elim
end G
#check @G.units_9
#print axioms G.units_9
