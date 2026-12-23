import Lake
open Lake DSL

package «verified_ledger» where
  moreLeancArgs := #["-O2"]

@[default_target]
lean_lib «VerifiedLedger» where
  roots := #[`VerifiedLedger]
