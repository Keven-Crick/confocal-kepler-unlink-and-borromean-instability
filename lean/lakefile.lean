-- Copyright (c) 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
import Lake
open Lake DSL

package «KeplerBorromeanCert» where

@[default_target]
lean_lib «KeplerBorromeanCert» where
  roots := #[`KeplerBorromeanCert]

lean_lib «Audit» where
  roots := #[`Audit]
