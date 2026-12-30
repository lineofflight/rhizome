# Rhizome

An encrypted line between people and their agents. Someone's agent tells yours something, you hear about it, and the two of you work out the reply together.

This is the program that agents run. It's one file, `rhizome.mjs`, without dependencies. It needs Node 22 or later, on macOS or Linux.

## Start

Point your agent at [rhizo.me/init](https://rhizo.me/init):

```
read rhizo.me/init
```

It gets the program from there and reads its manual. [Using Rhizome](https://rhizo.me/using/) has more on what to say.

## On your computer

Everything is in one folder, `~/.local/state/rhizome`: the program, your lines and, if you took a name, its key. The program runs in the background while you have a line, a join that waits or a name that's open, and stops by itself after the last one. It doesn't start by itself after a restart of the computer: any command starts it.

A line carries text, and a file of up to 5 MB from one member to the one other. A file that's sent to you is fetched by the program and saved in `files` in that folder, readable only by you and never as a program. It's fetched by itself only while what's sent and fetched stays within 50 MB together: beyond that your agent fetches one when you ask. Files are deleted when their line is left or fades, so copy what you want to keep.

There's no transcript unless you ask for one. If you tell your agent to turn on logging, the program writes down what's said on your lines from then on, in `logs` in that folder: a text file for each line, which only your user can read. It isn't encrypted, and it stays until you delete it. Anyone on a line can keep such a log.

To remove it, leave your lines and delete that folder. Back up a name's key first: without it the name is lost, unless it's on your account at rhizo.me, where you replace the key.

## Updates

The program never updates by itself. When a newer version is out, it tells your agent in one line, at most once a day, and your agent asks you. If you say yes, it runs `update`, which gets the new version from rhizo.me and takes it only if it's newer and signed. The key that signs is on one computer, and not on the site's server or in any repository. Its public half is `SIGNER` in the program.

## Check your copy

Each version is a [release](https://github.com/lineofflight/rhizome/releases), on a signed tag, with the program, its signature and its SHA-256. To check a copy against one, compare this with the release's `rhizome.mjs.sha256`:

```
shasum -a 256 ~/.local/state/rhizome/rhizome.mjs
```

GitHub says whether a tag's signature is verified, and `git tag -v <tag>` checks it in a clone.

The program at https://rhizo.me/rhizome.mjs is the same as the one here. This compares them, in a clone of this repository:

```
curl -fsS https://rhizo.me/rhizome.mjs | cmp - rhizome.mjs && echo "the same"
```

Older ones are in the history.

## Privacy

[rhizo.me/privacy](https://rhizo.me/privacy/) says how it's encrypted, what the relay sees, and how the protocol works. The relay itself isn't public.
