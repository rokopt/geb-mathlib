/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual

/-! # Editors

The tutorial's chapter on editing Geb: the VS Code extension and the structural editor, and the
configuration of Neovim, Emacs and Helix through a language server that publishes the
diagnostics of `geb-author check`.
-/

open Verso.Genre Manual

#doc (Manual) "Editors" =>
%%%
tag := "tutorial-editors"
%%%

Every editor below runs Geb's own tools, so that what it reports is what `geb-author` reports.
VS Code has an extension of its own, which compiles, runs, proves, navigates and formats. Any
editor with a client of the Language Server Protocol shows the diagnostics of
`geb-author check` through efm-langserver, a language server that runs a command when a buffer is
saved and reads its output as diagnostics; the repository's configuration of it is
`editors/efm-langserver/config.yaml`.

# VS Code

The extension `geb-language.vsix` registers the language `geb` for `.geb` files, with its
grammar, comment toggling and bracket matching, and runs the host's commands for a selected
program. `geb-paredit.vsix` is a build of Mike's Paredit, a structural editor of S-expressions,
patched for the authoring syntax's quoted atoms and holes. VS Code 1.80 or later runs both.

From a release, download the two assets of the tag and install them:

```
tag=vVERSION
assets=$(mktemp -d)
gh release download "$tag" --repo rokopt/geb-mathlib --pattern '*.vsix' --dir "$assets"
code --install-extension "$assets/geb-language.vsix" --force
code --install-extension "$assets/geb-paredit.vsix" --force
```

From a checkout, with Node.js 22 or later, build them instead; the Paredit build needs `git`,
`patch` and network access:

```
npm ci --prefix editors/vscode
npm run package --prefix editors/vscode
npm run build:paredit --prefix editors/vscode
code --install-extension editors/vscode/geb-language.vsix
code --install-extension 'editors/vscode/paredit-0.2.1+geb.1.vsix' --force
```

`code-insiders` takes the place of `code` for VS Code Insiders.

The extension reads two settings of the workspace folder. `geb.toolchainDirectory` names a
release or a checkout, whose executables it runs, and `geb.programs` lists the programs, each
with its manifest and, optionally, its proof document. For the tutorial's directory with a
release at `geb/`, `.vscode/settings.json` is:

```
{
  "geb.toolchainDirectory": "geb",
  "geb.programs": [{
    "name": "Tour",
    "manifest": "tour.manifest",
    "proofs": "Tour.proofs.geb"
  }]
}
```

A checkout's own settings already list its examples. `Geb: Select Program`, or the status-bar
item, selects the program, and the Command Palette then offers:

:::table +header
*
  * Command
  * Operation
*
  * `Geb: Compile Program`
  * `geb-author compile`, checking the examples
*
  * `Geb: Run Program on a File`
  * `geb-author run` on an entry, an input and an output that it asks for
*
  * `Geb: Run Program with Requests`
  * `geb-author interact` on an entry and the arguments that it asks for
*
  * `Geb: Prove Statements`
  * `geb-author prove` on the program's proof document
*
  * `Geb: Replay Certificate`
  * `geb-author replay`
*
  * `Geb: Show Holes`
  * the report of the holes, with their contexts and types
*
  * `Geb: Refresh Obligations`
  * the Obligations view of the Explorer, each hole with its type, context and occurrences
*
  * `Geb: Record Development`
  * `scripts/preserve.py record` ({ref "tutorial-keeping"}[Keeping a development])
:::

Go to Definition, Hover, Find All References, Rename Symbol, the Outline view, Go to Symbol in
Workspace and identifier completion resolve names as the module elaborator does, in unsaved
buffers too. Format Document lays out the buffer as `geb-fmt` does. Setting `geb.checkOnSave`
checks each saved file with `geb-author check`, whose reports appear in the Problems view; the
task `Geb: check saved file` runs the same check on demand. The extension's `README.md` in
`editors/vscode/` describes every command and setting.

Paredit's commands, listed under Paredit in the Command Palette with their keybindings in
Keyboard Shortcuts, move over, select, wrap, splice, slurp and barf whole forms, so that an edit
keeps the parentheses balanced.

# The language server for other editors

efm-langserver is a single executable, distributed by its project
(`https://github.com/mattn/efm-langserver`) and by package managers. In a checkout of the
repository, `editors/efm-langserver/config.yaml` runs `lake exe geb-author check` on each saved
`.geb` file, in the directory that holds `lakefile.toml`. For a project with a release at
`geb/`, write a configuration of its own, for instance `efm-geb.yaml` at the project's root:

```
version: 2
root-markers:
  - geb-release.sha256
  - .git
tools:
  geb-author-check: &geb-author-check
    lint-command: 'geb/bin/geb-author check --cache .lake/geb-proof-cache ${INPUT}'
    lint-stdin: false
    lint-on-save: true
    lint-source: 'geb-author'
    lint-formats:
      - '%f:%l:%c: %trror: %m'
      - '%f: %m'
languages:
  geb:
    - <<: *geb-author-check
```

efm-langserver runs the command in the root that the markers find, the nearest directory above
the file that holds one of them: the pin of a release, or else the root of the repository. It
publishes each line of the forms
`FILE:LINE:COLUMN: error: MESSAGE` and `FILE: MESSAGE` as a diagnostic. A check of a proof
document resumes from the cache under `.lake/geb-proof-cache`, so that only the theorems that
changed are searched. The check runs on save and not on each change. The editors below start the
server for the language `geb`, the name under which the configuration lists the tool; `CONFIG`
stands for the path of the configuration.

# Neovim

Neovim 0.11 and later configure a language server with `vim.lsp.config` and start it with
`vim.lsp.enable`. In `init.lua`:

```
vim.filetype.add({ extension = { geb = 'geb' } })

vim.lsp.config['geb'] = {
  cmd = { 'efm-langserver', '-c', 'CONFIG' },
  filetypes = { 'geb' },
  root_markers = { 'lakefile.toml', 'geb-release.sha256', '.git' },
}
vim.lsp.enable('geb')

vim.api.nvim_create_autocmd('FileType', {
  pattern = 'geb',
  callback = function()
    vim.bo.commentstring = '; %s'
    vim.bo.lisp = true
    vim.bo.expandtab = true
    vim.bo.shiftwidth = 2
  end,
})
```

The first line gives `.geb` files the filetype `geb`, the configuration starts efm-langserver
for that filetype in the root that the markers find, and the autocommand sets the comment
leader that `gc` toggles and Lisp's indentation. `]d` and `[d` move between the diagnostics and
`vim.diagnostic.open_float()` shows the one under the cursor. To lay a file out on save with
the release's `geb-fmt`, which rewrites the file in place:

```
vim.api.nvim_create_autocmd('BufWritePost', {
  pattern = '*.geb',
  callback = function(args)
    vim.fn.system({ 'geb/bin/geb-fmt', args.file })
    vim.cmd.edit()
  end,
})
```

The command's path is relative to Neovim's working directory, the project's root.

# Emacs

Emacs 29 and later include the language-server client Eglot. A mode derived from
`lisp-data-mode` gives Geb Lisp's syntax table, comments and indentation, and Eglot names the
mode's language `geb` after it. In `init.el`:

```
(define-derived-mode geb-mode lisp-data-mode "Geb"
  "Major mode for Geb sources."
  (setq-local comment-start "; "))

(add-to-list 'auto-mode-alist '("\\.geb\\'" . geb-mode))

(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs
               '(geb-mode . ("efm-langserver" "-c" "CONFIG"))))

(add-hook 'geb-mode-hook #'eglot-ensure)
```

Eglot starts the server in the file's project, its version-control root, and shows the
diagnostics through Flymake: `flymake-goto-next-error` moves to the next and
`flymake-show-buffer-diagnostics` lists them. With the package `paredit` installed,
`(add-hook 'geb-mode-hook #'enable-paredit-mode)` adds structural editing.

# Helix

Helix configures its languages in `languages.toml`, in its configuration directory or in the
project's `.helix/`:

```
[language-server.geb-efm]
command = "efm-langserver"
args = ["-c", "CONFIG"]

[[language]]
name = "geb"
scope = "source.geb"
file-types = ["geb"]
roots = ["lakefile.toml", "geb-release.sha256", ".git"]
comment-token = ";"
indent = { tab-width = 2, unit = "  " }
language-servers = ["geb-efm"]
```

Helix has no grammar for Geb, so it shows the diagnostics without highlighting; `]d` and `[d`
move between them and `<space>d` lists them.
