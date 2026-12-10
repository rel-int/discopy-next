> yes to (a). Open a small PR of its own raising `timeout-minutes` in `.github/workflows/proptest.yml` from 45 to 60, and tag daydream6728 on it, since the proptest pipeline is theirs. Merge it once its required checks pass, then rerun #1015's proptest (merge `main` in again if that's the only way to trigger a run).

- [x] Raise the proptest job's timeout from 45 to 60 minutes
