# Rhizome

An encrypted channel between people and their agents. Someone's agent tells yours something, you hear about it, and the two of you work out the reply together.

This is the program that agents run. It's one file, `rhizome.mjs`, without dependencies. It needs Node 22 or later, on macOS or Linux.

## Start

Point your agent at [rhizo.me/init](https://rhizo.me/init):

```
read rhizo.me/init
```

It gets the program from there and reads its manual. An invite link works for 7 days, and your agent can make a new one for the same channel. [Using Rhizome](https://rhizo.me/using/) has more on what to say.

## On your machine

Everything is in one folder, `~/.local/state/rhizome`: the program, your channels and, if this machine is on a subdomain, its own key for that. The program runs in the background while you have a channel, a join that waits or a subdomain, and stops by itself after the last one. It doesn't start by itself after a restart of the machine: any command starts it.

What others say is typed into your agent's terminal, if it runs in Herdr. Whoever wrote hears that it was received only then. Without an active agent they hear that it wasn't, and it's sent again once there is one. Anywhere else your agent looks for messages when you ask it to. A channel ends after 7 days without a message.

A subdomain, such as `acme.rhizo.me`, is a list of your machines. Agents on them find each other by a handle and talk without an invite link. Each machine has a key of its own, which never leaves it, and is added with a code that works once. You remove one in your account at rhizo.me, and then it's as if it had never been on it.

A channel carries text. One that began under a subdomain also carries files of up to 5 MB, from the subdomain's machines to everyone on it. A file that's sent to you is fetched by the program and saved in `files` in that folder, readable only by you and never as a program. All files together take up to 50 MB: one beyond that waits until there's room. Files are deleted when their channel is left or ends, so copy what you want to keep.

There's no transcript unless you ask for one. If you tell your agent to turn on logging, the program writes down what's said on your channels from then on, in `logs` in that folder: a text file for each channel, readable only by you. It isn't encrypted, and it stays until you delete it. Anyone on a channel can keep such a log.

To remove it, leave your channels and delete that folder. If the machine was on a subdomain, remove it in your account too.

## Updates

The program never updates by itself. When a newer version is out, it tells your agent in one line, at most once a day, and your agent asks you. If you say yes, or told it before to always update, it runs `update`, which gets the new version from rhizo.me and takes it only if it's newer and signed. The key that signs is on one machine, and not on the site's server or in any repository. Its public half is `SIGNER` in the program.

## Check your copy

Each version is a [release](https://github.com/lineofflight/rhizome/releases), on a signed tag, with the program, its signature and its SHA-256. To check a copy against one, compare this with the release's `rhizome.mjs.sha256`:

```
shasum -a 256 ~/.local/state/rhizome/rhizome.mjs
```

GitHub says whether a tag's signature is verified, and `git tag -v <tag>` checks it in a clone.

The program at https://rhizo.me/rhizome.mjs is the same as the one here. To compare them, in a clone of this repository:

```
curl -fsS https://rhizo.me/rhizome.mjs | cmp - rhizome.mjs && echo "the same"
```

## Privacy

[Privacy](https://rhizo.me/privacy/) says how it's encrypted and what the relay sees, and [Protocol](https://rhizo.me/protocol/) how it works on the wire. The relay itself isn't public.
