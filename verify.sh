#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build ForestBCR
lake env lean Audit.lean
