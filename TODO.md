> <!-- cubic:v=1b35e14d-5ee8-42b1-bfbe-c53db6f92e2e -->
> <!-- cubic:review-run=002072e1-606b-5c7f-92bf-f1263a3eb1af -->
> <!-- metadata:{"confidence":9} -->
> P2: The multi-wire `Maybe` boundary can be bypassed with one packed `Row` argument. Validate the unpacked wire values rather than checking only calls with more than one positional argument.
>
> <details>
> <summary>Prompt for AI agents</summary>
>
> ```text
> Check if this issue is valid — if so, understand the root cause and fix it. When an issue isn't valid or won't be fixed in this PR, reply in its thread with the reason and then resolve the thread. At discopy/kleisli/multiplicative.py, line 279:
>
> <comment>The multi-wire `Maybe` boundary can be bypassed with one packed `Row` argument. Validate the unpacked wire values rather than checking only calls with more than one positional argument.</comment>
>
> <file context>
> @@ -274,6 +276,8 @@ def id(cls, dom: Ty) -> Channel:
>
>      def raw(self, *xs):
>          """ Call ``self``, keeping the packed monadic type as is. """
> +        if len(xs) > 1:
> +            channel._check_input(type(self).monad, *xs)
>          return self.inside(pack_value(xs))
> </file context>
> ```
>
> </details>
>
> ```suggestion
>         channel._check_input(
>             type(self).monad, *unpack_value(pack_value(xs), self.dom))
> ```
> <!-- cubic:v=965361c0-0e68-4896-8851-84a61329df29 -->
> <!-- cubic:review-run=002072e1-606b-5c7f-92bf-f1263a3eb1af -->
> <!-- metadata:{"confidence":6} -->
> P3: The `Equation` docstring still says the sample is `Function.arguments`, but the code now uses `channel._arguments`, which excludes `None` for `Maybe`. Update the docstring to say the sample excludes arguments the monad reserves.
>
> <details>
> <summary>Prompt for AI agents</summary>
>
> ```text
> Check if this issue is valid — if so, understand the root cause and fix it. When an issue isn't valid or won't be fixed in this PR, reply in its thread with the reason and then resolve the thread. At discopy/kleisli/additive.py, line 306:
>
> <comment>The `Equation` docstring still says the sample is `Function.arguments`, but the code now uses `channel._arguments`, which excludes `None` for `Maybe`. Update the docstring to say the sample excludes arguments the monad reserves.</comment>
>
> <file context>
> @@ -303,7 +303,8 @@ def Equation(cls, *terms: Channel) -> AbstractEquation:
>              term.dom, term.cod, tuple(
>                  cls.monad.observe(term(*args))
> -                for args in Function.arguments(term.dom))))
> +                for args in channel._arguments(
> +                    cls.monad, Function, term.dom))))
>
> </file context>
> ```
>
> </details>
> <!-- cubic:v=22917eae-9d7c-4956-9086-5adf45d684a2 -->
> <!-- cubic:review-run=002072e1-606b-5c7f-92bf-f1263a3eb1af -->
> <!-- metadata:{"confidence":9} -->
> P3: These helpers are private by name but are used as a cross-module API. Rename them to public module functions, or expose the validation/sample interface without leading-underscore access.
>
> <details>
> <summary>Prompt for AI agents</summary>
>
> ```text
> Check if this issue is valid — if so, understand the root cause and fix it. When an issue isn't valid or won't be fixed in this PR, reply in its thread with the reason and then resolve the thread. At discopy/kleisli/channel.py, line 42:
>
> <comment>These helpers are private by name but are used as a cross-module API. Rename them to public module functions, or expose the validation/sample interface without leading-underscore access.</comment>
>
> <file context>
> @@ -33,12 +33,25 @@
>      assert_iscomposable, assert_ismember, category, factory_name)
>
>
> +def _accepts(monad, args):
> +    return monad is not Maybe or all(x is not None for x in args)
> +
> </file context>
> ```
>
> </details>

- [WIP] @T-8ee4caad-2026-12-16 08:42 Validate packed Maybe inputs and align the shared sampling code and documentation
